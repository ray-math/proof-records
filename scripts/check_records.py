"""Check index links and recorded file hashes offline. This does not invoke Lean."""
import hashlib
import json
from pathlib import Path
import re
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]


def check_hash(path, expected):
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError(f"SHA-256 mismatch for {path.relative_to(ROOT)}")


def check_index():
    index = (ROOT / "README.md").read_text(encoding="utf-8")
    for link in re.findall(r"\]\(([^)]+)\)", index):
        url = urlsplit(link)
        if url.scheme or url.netloc:
            continue
        path = ROOT / (url.path or "README.md")
        if not path.exists():
            raise FileNotFoundError(link)
        if url.fragment:
            # The index links to simple English Markdown headings.
            headings = re.findall(r"^#+ (.+)$", path.read_text(encoding="utf-8"), re.M)
            if url.fragment not in {h.lower().replace(" ", "-") for h in headings}:
                raise ValueError(f"Missing section for {link}")


def check_receipt(receipt):
    record = json.loads(receipt.read_text(encoding="utf-8"))
    package = receipt.parent.parent / record["package_root"]
    frozen = record["frozen_sha256_relative_to_lean"]
    for name, expected in frozen.items():
        check_hash(package / name, expected)
    for run in record["runs"]:
        check_hash(receipt.parent / run["output_file"], run["sha256"])
    print(f"{receipt.parent.parent.name}: {len(frozen)} files and {len(record['runs'])} logs match")


def main():
    check_index()
    for name in ("sharp-matching", "binary-flats", "abelian-spectrum", "symmetric-plexes"):
        check_preprint(name)
    print("Index links and preprint checksums OK")
    for name in ("erdos1011-41", "erdos1011-42", "erdos1011-43"):
        check_receipt(ROOT / name / "verification" / "final-checks.json")


def check_preprint(name):
    paper = ROOT / name
    metadata = (paper / "README.md").read_text(encoding="utf-8")
    digest = re.search(r"PDF SHA-256 `([a-f0-9]{64})`", metadata)
    if not digest:
        raise ValueError("Missing PDF checksum")
    check_hash(paper / f"{name}.pdf", digest[1])


if __name__ == "__main__":
    main()
