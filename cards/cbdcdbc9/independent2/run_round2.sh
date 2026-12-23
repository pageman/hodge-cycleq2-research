#!/bin/bash
cd /workspace/_hxn_work/verifier_scratch/card2b
for s in farkas_exact_check farkas_full_exact verifier_card2 lean_data_check rank_check; do
  echo "===== RUNNING $s =====" >> round2_runner.log
  start=$(date +%s)
  python3 $s.py > $s.log 2>&1
  rc=$?
  end=$(date +%s)
  echo "exit=$rc $s  elapsed=$((end-start))s" >> round2_runner.log
done
echo "ALL DONE" >> round2_runner.log
