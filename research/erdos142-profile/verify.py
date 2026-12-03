"""Rebuild the profile-to-integers bridge from two pinned sources and audit its axioms."""

import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from urllib.error import HTTPError
from urllib.request import urlopen


FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
CAPREST = "caprest/open-math-agents/362d5d3c2c52768670f5056302a713cd6bda7d5f/research/erdos142"
RESPARKOS = "ReSparkOS/open-math-agents/ba7f968a302b85505d2679add730e9b2e77d5fcd/research/erdos-142/outputs"

# Git blob IDs at the cited commits, in dependency order.
EXTERNAL = [
    (CAPREST, "ProfileBlock", "f40b44001f9cdf192bf7c504b43b8f83a1845ff3"),
    (RESPARKOS, "AnisotropicMidpoint", "65b37eee5c921498fb8865ba9723f874b79a10cc"),
    (RESPARKOS, "NarrowLayerGluing", "b459355592c09c903b3d20606f00b4474d2217d6"),
    (RESPARKOS, "PerspectiveMidpoint", "fb29747e84fcc352976b7148f5346fa0be3182bd"),
    (RESPARKOS, "RefinedRowGeometry", "af51cb18ad90ed573521b99433b2f6644a412300"),
    (RESPARKOS, "RefinedPerspectiveRank", "574ec720e61048336f0fd26a983779194b063adc"),
    (RESPARKOS, "RefinedTileHeight", "d8337ff0ea617db3cac70c5dcda0ec6dd39d223c"),
    (RESPARKOS, "RefinedOldHeight", "b787ba5de19a21414aa3584139d0e4394072d8e9"),
    (RESPARKOS, "RefinedTileArea", "fef64456b4396bf787ef24b386f5f0447b3ebe4f"),
    (RESPARKOS, "SevenRowGeometry", "3942d5be298bdc0e0a66c7aeb1b5a3fab460bca9"),
    (RESPARKOS, "SevenScoreReturns", "7e092f9187fcf77c2060ff6bb53beb9f4b229936"),
    (RESPARKOS, "SevenTileHeight", "8f0d14a70731825a4508cd8a4da07697b443055c"),
    (RESPARKOS, "SevenTileArea", "5f85d8ea4fcc6a871fa7447ec46778a6c15e7dfe"),
    (RESPARKOS, "IntegerHeightSlice", "eaafbde993c6fb6656994ceba380cc478b263016"),
    (RESPARKOS, "RadixHeightSlope", "4c6a332cd12933526d00fa45c791a392f3a96a24"),
    (RESPARKOS, "HaarOffsetCount", "720cd96f38a83c98719a312b1c532c6f22243041"),
    (RESPARKOS, "TileHaarMass", "c3ded064d427314b88f18156534c3b56f343d814"),
    (RESPARKOS, "HeavyHeightSlice", "ff170bea5daffa66f923df1024e89d8897be2dc6"),
    (RESPARKOS, "RadixBoundOptimization", "5f0ac9701156b7e4ea42334a49b6d99e2c969ae5"),
]
PROJECT_MODULES = ["ProgressionProduct", "Extremal", "BehrendTransfer"]
BRIDGE_MODULES = ["ProfileTileAdapter", "ProfileMass", "ProfileCoefficient", "ProfileLimit",
                  "ProfileIntegerBound", "ProfileQuantitative"]
THEOREMS = [
    "ProfileIntegerBound.finite_bound",
    "ProfileIntegerBound.leading_integer_bound",
    "ProfileIntegerBound.leading_erdos_bound",
    "ProfileQuantitative.erdos_bound",
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def external_source(remote, name, blob, directories):
    if directories:
        paths = [directory / (name + ".lean") for directory in directories]
        path = next((p for p in paths if p.is_file()), None)
        if path is None:
            raise SystemExit(f"Missing pinned source {name}.lean in --upstream-sources")
        data = path.read_bytes()
    else:
        url = f"https://raw.githubusercontent.com/{remote}/{name}.lean"
        try:
            with urlopen(url, timeout=60) as response:
                data = response.read()
        except HTTPError as error:
            if error.code != 429:
                raise
            repo = "/".join(remote.split("/")[:2])
            with urlopen(f"https://api.github.com/repos/{repo}/git/blobs/{blob}", timeout=60) as response:
                data = base64.b64decode(json.load(response)["content"])
    lf = data.replace(b"\r\n", b"\n")
    for content in (data, lf, lf.replace(b"\n", b"\r\n")):
        header = f"blob {len(content)}\0".encode()
        if hashlib.sha1(header + content).hexdigest() == blob:
            return content
    raise SystemExit(f"Source mismatch for {name}.lean (expected Git blob {blob})")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path, help="prepared formal-conjectures checkout")
    parser.add_argument("--project", type=Path, help="directory containing Erdos142Work")
    parser.add_argument("--upstream-sources", type=Path, nargs="+", help="offline directories of pinned .lean sources")
    parser.add_argument("--lake", default="lake", help="Lake executable")
    args = parser.parse_args()

    formal = args.formal_conjectures.resolve()
    bridge = Path(__file__).resolve().parent
    project = (args.project or bridge.parent.parent).resolve()
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=formal, text=True).strip()
    if head != FORMAL:
        raise SystemExit(f"Expected formal-conjectures {FORMAL}, found {head}")

    with tempfile.TemporaryDirectory(prefix="erdos142-profile-") as directory:
        build = Path(directory)
        env = os.environ.copy()
        env["LEAN_PATH"] = str(build)

        def compile_module(source):
            print(f"Checking {source.relative_to(build)}", flush=True)
            subprocess.run([args.lake, "env", "lean", "-R", str(build), "-o",
                            str(source.with_suffix(".olean")), str(source)],
                           cwd=formal, env=env, check=True)

        for repo, name, blob in EXTERNAL:
            source = build / (name + ".lean")
            source.write_bytes(external_source(repo, name, blob, args.upstream_sources))
            compile_module(source)
        (build / "Erdos142Work").mkdir()
        for name in PROJECT_MODULES:
            relative = Path("Erdos142Work") / (name + ".lean")
            shutil.copyfile(project / relative, build / relative)
            compile_module(build / relative)
        for name in BRIDGE_MODULES:
            source = build / (name + ".lean")
            shutil.copyfile(bridge / source.name, source)
            compile_module(source)

        audit = build / "Audit.lean"
        audit.write_text("import ProfileQuantitative\n" + "".join(
            f"#print axioms {name}\n" for name in THEOREMS), encoding="utf-8")
        result = subprocess.run([args.lake, "env", "lean", "-R", str(build), str(audit)],
                                cwd=formal, env=env, capture_output=True, text=True)
        print(result.stdout, end="")
        print(result.stderr, end="")
        result.check_returncode()
        for theorem in THEOREMS:
            match = re.search(r"'" + re.escape(theorem) + r"' depends on axioms:\s*\[([^\]]*)\]",
                              result.stdout)
            if not match or not set(match[1].split(", ")) <= ALLOWED_AXIOMS:
                raise SystemExit(f"Axiom audit failed for {theorem}")


if __name__ == "__main__":
    main()
