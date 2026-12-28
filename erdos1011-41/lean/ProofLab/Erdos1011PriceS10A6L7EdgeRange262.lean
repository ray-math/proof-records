import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange262Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange262Table : List Erdos1011PriceWitness := [
  ⟨262, 2, 10, 10, 32⟩,
  ⟨262, 4, 10, 10, 32⟩,
  ⟨262, 256, 10, 10, 32⟩,
  ⟨262, 258, 10, 12, 44⟩,
  ⟨262, 260, 10, 12, 44⟩,
  ⟨263, 1, 10, 8, 40⟩,
  ⟨263, 2, 10, 10, 40⟩,
  ⟨263, 4, 10, 8, 40⟩,
  ⟨263, 5, 10, 10, 60⟩,
  ⟨263, 256, 10, 10, 40⟩,
  ⟨263, 257, 8, 10, 62⟩,
  ⟨263, 258, 8, 12, 60⟩,
  ⟨263, 260, 8, 10, 62⟩,
  ⟨263, 261, 8, 12, 66⟩,
  ⟨264, 8, 10, 10, 28⟩,
  ⟨264, 256, 10, 12, 22⟩,
  ⟨264, 264, 0, 12, 24⟩,
  ⟨265, 1, 10, 10, 34⟩,
  ⟨265, 8, 10, 10, 34⟩,
  ⟨265, 9, 10, 10, 44⟩,
  ⟨265, 256, 10, 12, 32⟩,
  ⟨265, 257, 8, 12, 44⟩,
  ⟨265, 264, 8, 12, 44⟩,
  ⟨265, 265, 0, 12, 36⟩,
  ⟨266, 2, 10, 8, 36⟩,
  ⟨266, 8, 10, 8, 36⟩,
  ⟨266, 10, 10, 10, 46⟩,
  ⟨266, 256, 8, 12, 32⟩,
  ⟨266, 258, 8, 12, 42⟩,
  ⟨266, 264, 8, 12, 42⟩,
  ⟨266, 266, 0, 12, 36⟩,
  ⟨267, 1, 10, 10, 42⟩,
  ⟨267, 2, 10, 8, 42⟩,
  ⟨267, 8, 10, 8, 40⟩,
  ⟨267, 9, 10, 10, 62⟩,
  ⟨267, 10, 10, 10, 62⟩,
  ⟨267, 256, 8, 10, 42⟩,
  ⟨267, 257, 8, 12, 58⟩,
  ⟨267, 258, 8, 10, 60⟩,
  ⟨267, 264, 8, 10, 60⟩,
  ⟨267, 265, 8, 12, 62⟩,
  ⟨267, 266, 8, 12, 64⟩,
  ⟨268, 4, 10, 10, 32⟩,
  ⟨268, 8, 10, 10, 32⟩,
  ⟨268, 256, 10, 10, 32⟩,
  ⟨268, 260, 10, 12, 44⟩,
  ⟨268, 264, 10, 12, 44⟩,
  ⟨269, 1, 10, 8, 40⟩,
  ⟨269, 4, 10, 8, 42⟩,
  ⟨269, 5, 10, 10, 62⟩,
  ⟨269, 8, 10, 10, 42⟩,
  ⟨269, 9, 10, 10, 62⟩,
  ⟨269, 256, 8, 10, 42⟩,
  ⟨269, 257, 8, 10, 60⟩,
  ⟨269, 260, 8, 10, 60⟩,
  ⟨269, 261, 8, 12, 64⟩,
  ⟨269, 264, 8, 12, 58⟩,
  ⟨269, 265, 8, 12, 62⟩,
  ⟨270, 2, 10, 8, 40⟩,
  ⟨270, 4, 10, 10, 40⟩,
  ⟨270, 8, 10, 8, 40⟩,
  ⟨270, 10, 10, 10, 60⟩,
  ⟨270, 256, 10, 10, 40⟩,
  ⟨270, 258, 8, 10, 62⟩,
  ⟨270, 260, 8, 12, 60⟩,
  ⟨270, 264, 8, 10, 62⟩,
  ⟨270, 266, 8, 12, 66⟩]

theorem erdos1011PriceS10A6L7EdgeRange262Keys : erdos1011PriceS10A6L7EdgeRange262Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange262Domain 262 9 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange262Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange262Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange262 {R J : Nat}
    (hR : 262 ≤ R ∧ R < 271) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange262Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange262Keys erdos1011PriceS10A6L7EdgeRange262Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange262
