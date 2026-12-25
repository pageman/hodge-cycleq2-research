#!/usr/bin/env python3
"""Write selected_rows.json from the sparse null vector found over F101.

The modular sweep writes sparse_null_f101.json; the exact rational test
reads the support from selected_rows.json.
"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
d = json.loads((HERE / "sparse_null_f101.json").read_text())
out = {"selected": d["selected"], "modulus": d["modulus"],
       "target_row": d["target_row"], "support": d["support"],
       "y_dot_b": d["y_dot_b"]}
(HERE / "selected_rows.json").write_text(json.dumps(out, indent=1))
print("wrote selected_rows.json:", len(out["selected"]), "rows, target",
      out["target_row"], "y.b =", out["y_dot_b"])
