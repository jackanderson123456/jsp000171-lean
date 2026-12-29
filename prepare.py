"""Prepare the attributed proportional-threshold dependency, online or from a local tree.

Pass a source directory to work offline. Every requested file is pinned by
commit and SHA-256. The three compatibility edits concern tactic or lemma names.
"""
import hashlib
import json
from pathlib import Path
import sys
import urllib.request

ROOT = Path(__file__).resolve().parent
REV = "1126c1415e34680765428e289264f71c9441bffb"
URL = "https://raw.githubusercontent.com/1337isnot1337/solved-conjectures/" + REV + "/"
MANIFEST = ROOT / "third_party" / "Davis" / "pins.json"


def prepare(source=None):
    pins = json.loads(MANIFEST.read_text(encoding="utf-8"))
    for name, pin in sorted(pins.items()):
        path = "lean/Conjectures/" + name
        if source:
            data = (source / path).read_bytes()
        else:
            with urllib.request.urlopen(URL + path, timeout=60) as response:
                data = response.read()
        if hashlib.sha256(data).hexdigest() != pin["source"]:
            raise SystemExit("Unexpected upstream file " + name)
        text = data.decode("utf-8")
        if name in {"Erdos176Moments.lean", "Erdos176Patterns.lean"}:
            text = text.replace("dite_eq_left ", "dif_pos ")
        if name == "Erdos176Moments.lean":
            text = text.replace("Finset.prod_le_prod₀", "Finset.prod_le_prod")
        generated = text.encode("utf-8")
        if hashlib.sha256(generated).hexdigest() != pin["generated"]:
            raise SystemExit("Unexpected compatibility output " + name)
        dest = ROOT / "Conjectures" / name
        dest.parent.mkdir(exist_ok=True)
        if dest.exists() and dest.read_bytes() != generated:
            raise SystemExit("Please move the existing local edit aside at " + str(dest))
        if not dest.exists():
            dest.write_bytes(generated)
        print("Verified upstream and generated", name)


if __name__ == "__main__":
    prepare(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
