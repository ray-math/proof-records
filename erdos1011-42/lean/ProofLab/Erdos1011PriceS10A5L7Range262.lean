import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range262Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range262Table : List Erdos1011PriceWitness := [
  ⟨262, 2, 10, 10, 30⟩,
  ⟨262, 4, 10, 10, 30⟩,
  ⟨262, 256, 10, 10, 30⟩,
  ⟨262, 258, 10, 10, 40⟩,
  ⟨262, 260, 10, 10, 40⟩,
  ⟨263, 1, 10, 8, 40⟩,
  ⟨263, 2, 10, 10, 40⟩,
  ⟨263, 4, 10, 8, 40⟩,
  ⟨263, 5, 10, 10, 60⟩,
  ⟨263, 256, 10, 10, 40⟩,
  ⟨263, 257, 8, 10, 60⟩,
  ⟨263, 258, 8, 10, 56⟩,
  ⟨263, 260, 8, 10, 60⟩,
  ⟨263, 261, 8, 10, 60⟩,
  ⟨264, 8, 10, 10, 20⟩,
  ⟨264, 256, 10, 10, 20⟩,
  ⟨264, 264, 0, 10, 20⟩,
  ⟨265, 1, 10, 10, 30⟩,
  ⟨265, 8, 10, 10, 30⟩,
  ⟨265, 9, 10, 10, 40⟩,
  ⟨265, 256, 10, 10, 30⟩,
  ⟨265, 257, 8, 10, 40⟩,
  ⟨265, 264, 8, 10, 40⟩,
  ⟨265, 265, 0, 10, 30⟩,
  ⟨266, 2, 10, 8, 30⟩,
  ⟨266, 8, 10, 8, 30⟩,
  ⟨266, 10, 10, 10, 40⟩,
  ⟨266, 256, 8, 10, 30⟩,
  ⟨266, 258, 8, 10, 38⟩,
  ⟨266, 264, 8, 10, 38⟩,
  ⟨266, 266, 0, 10, 30⟩,
  ⟨267, 1, 10, 10, 40⟩,
  ⟨267, 2, 10, 8, 40⟩,
  ⟨267, 8, 10, 8, 38⟩,
  ⟨267, 9, 10, 10, 60⟩,
  ⟨267, 10, 10, 10, 60⟩,
  ⟨267, 256, 8, 10, 40⟩,
  ⟨267, 257, 8, 10, 54⟩,
  ⟨267, 258, 8, 10, 56⟩,
  ⟨267, 264, 8, 10, 58⟩,
  ⟨267, 265, 8, 10, 56⟩,
  ⟨267, 266, 8, 10, 58⟩,
  ⟨268, 4, 10, 10, 30⟩,
  ⟨268, 8, 10, 10, 30⟩,
  ⟨268, 256, 10, 10, 30⟩,
  ⟨268, 260, 10, 10, 40⟩,
  ⟨268, 264, 10, 10, 40⟩,
  ⟨269, 1, 10, 8, 38⟩,
  ⟨269, 4, 10, 8, 40⟩,
  ⟨269, 5, 10, 10, 60⟩,
  ⟨269, 8, 10, 10, 40⟩,
  ⟨269, 9, 10, 10, 60⟩,
  ⟨269, 256, 8, 10, 40⟩,
  ⟨269, 257, 8, 10, 58⟩,
  ⟨269, 260, 8, 10, 56⟩,
  ⟨269, 261, 8, 10, 58⟩,
  ⟨269, 264, 8, 10, 54⟩,
  ⟨269, 265, 8, 10, 56⟩,
  ⟨270, 2, 10, 8, 40⟩,
  ⟨270, 4, 10, 10, 40⟩,
  ⟨270, 8, 10, 8, 40⟩,
  ⟨270, 10, 10, 10, 60⟩,
  ⟨270, 256, 10, 10, 40⟩,
  ⟨270, 258, 8, 10, 60⟩,
  ⟨270, 260, 8, 10, 56⟩,
  ⟨270, 264, 8, 10, 60⟩,
  ⟨270, 266, 8, 10, 60⟩]

theorem erdos1011PriceS10A5L7Range262Keys : erdos1011PriceS10A5L7Range262Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range262Domain 262 9 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range262Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range262Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range262 {R J : Nat}
    (hR : 262 ≤ R ∧ R < 271) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range262Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range262Keys erdos1011PriceS10A5L7Range262Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range262
