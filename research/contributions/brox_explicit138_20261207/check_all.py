#!/usr/bin/env python3
"""Execute the direct builder, both transformations, and independent finite checks."""
from pathlib import Path
import subprocess,sys,json,hashlib
HERE=Path(__file__).resolve().parent
for item in json.loads((HERE/'SOURCE-PINS.json').read_text())['files']:
    data=(HERE/item['path']).read_bytes()
    assert hashlib.sha256(data).hexdigest()==item['sha256'],item['path']
for program in [
    ('python','computation/three_label_specified141_20261207/build.py'),
    ('python','computation/three_label_specified141_20261207/check.py'),
    ('node','computation/three_label_specified140_20261207/build.mjs'),
    ('node','computation/three_label_specified138_linear_20261207/build.mjs'),
    ('python','computation/three_label_specified138_linear_20261207/check_endpoint.py'),
    ('python','papers/contact_heights/split_contact_specialization_20261206/check.py'),
    ('python','check_candidate.py')
]:
    cmd=[sys.executable,'-B'] if program[0]=='python' else ['node']
    subprocess.run(cmd+[str(HERE/program[1])],check=True)
