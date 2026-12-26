import ProofLab.Erdos1011Exact42

#check erdos1011_exact_42

theorem erdos1011_exact_42_numeric :
    IsLeast (Erdos1011.thresholds 5 42) 330 := by
  exact erdos1011_exact_42

#print axioms erdos1011_exact_42
#print axioms erdos1011_exact_42_numeric
