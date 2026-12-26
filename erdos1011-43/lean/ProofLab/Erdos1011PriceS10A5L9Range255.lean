import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range255Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range255Table : List Erdos1011PriceWitness := [
  ⟨255, 1, 4, 2, 44⟩,
  ⟨255, 2, 4, 4, 44⟩,
  ⟨255, 4, 4, 4, 44⟩,
  ⟨255, 5, 4, 4, 70⟩,
  ⟨255, 8, 4, 4, 44⟩,
  ⟨255, 9, 4, 4, 70⟩,
  ⟨255, 10, 4, 6, 70⟩,
  ⟨255, 16, 4, 4, 44⟩,
  ⟨255, 17, 4, 4, 70⟩,
  ⟨255, 18, 4, 6, 70⟩,
  ⟨255, 20, 4, 6, 70⟩,
  ⟨255, 21, 4, 6, 90⟩,
  ⟨255, 32, 4, 4, 44⟩,
  ⟨255, 33, 4, 4, 70⟩,
  ⟨255, 34, 4, 6, 70⟩,
  ⟨255, 36, 4, 6, 70⟩,
  ⟨255, 37, 4, 6, 90⟩,
  ⟨255, 40, 4, 6, 70⟩,
  ⟨255, 41, 4, 6, 90⟩,
  ⟨255, 42, 4, 8, 92⟩,
  ⟨255, 64, 4, 4, 44⟩,
  ⟨255, 65, 4, 4, 70⟩,
  ⟨255, 66, 4, 6, 70⟩,
  ⟨255, 68, 4, 6, 70⟩,
  ⟨255, 69, 4, 6, 90⟩,
  ⟨255, 72, 4, 6, 70⟩,
  ⟨255, 73, 4, 6, 90⟩,
  ⟨255, 74, 3, 8, 92⟩,
  ⟨255, 80, 4, 6, 70⟩,
  ⟨255, 81, 4, 6, 90⟩,
  ⟨255, 82, 3, 8, 92⟩,
  ⟨255, 84, 4, 8, 92⟩,
  ⟨255, 85, 4, 8, 106⟩,
  ⟨255, 128, 4, 2, 44⟩,
  ⟨255, 129, 4, 4, 70⟩,
  ⟨255, 130, 4, 4, 70⟩,
  ⟨255, 132, 4, 4, 70⟩,
  ⟨255, 133, 4, 6, 90⟩,
  ⟨255, 136, 4, 4, 70⟩,
  ⟨255, 137, 4, 6, 90⟩,
  ⟨255, 138, 4, 6, 90⟩,
  ⟨255, 144, 4, 4, 70⟩,
  ⟨255, 145, 4, 6, 90⟩,
  ⟨255, 146, 4, 6, 90⟩,
  ⟨255, 148, 4, 6, 90⟩,
  ⟨255, 149, 4, 8, 106⟩,
  ⟨255, 160, 4, 4, 70⟩,
  ⟨255, 161, 4, 6, 90⟩,
  ⟨255, 162, 4, 6, 90⟩,
  ⟨255, 164, 4, 6, 90⟩,
  ⟨255, 165, 4, 8, 106⟩,
  ⟨255, 168, 4, 6, 90⟩,
  ⟨255, 169, 4, 8, 106⟩,
  ⟨255, 170, 4, 8, 106⟩,
  ⟨256, 256, 0, 10, 10⟩,
  ⟨257, 1, 10, 10, 20⟩,
  ⟨257, 256, 10, 10, 20⟩,
  ⟨258, 2, 8, 8, 20⟩,
  ⟨258, 256, 8, 8, 20⟩,
  ⟨258, 258, 0, 10, 20⟩,
  ⟨259, 1, 8, 10, 30⟩,
  ⟨259, 2, 10, 8, 30⟩,
  ⟨259, 256, 10, 8, 30⟩,
  ⟨259, 258, 10, 10, 40⟩,
  ⟨260, 4, 10, 10, 20⟩,
  ⟨260, 256, 10, 10, 20⟩,
  ⟨260, 260, 0, 10, 20⟩,
  ⟨261, 1, 10, 8, 30⟩,
  ⟨261, 4, 10, 8, 28⟩,
  ⟨261, 5, 10, 10, 40⟩,
  ⟨261, 256, 8, 10, 28⟩,
  ⟨261, 260, 8, 10, 38⟩,
  ⟨262, 2, 10, 8, 30⟩,
  ⟨262, 4, 8, 10, 28⟩,
  ⟨262, 256, 10, 8, 28⟩,
  ⟨262, 258, 10, 10, 40⟩,
  ⟨262, 260, 8, 10, 38⟩]

theorem erdos1011PriceS10A5L9Range255Keys : erdos1011PriceS10A5L9Range255Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range255Domain 255 8 := by decide +kernel

theorem erdos1011PriceS10A5L9Range255Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range255Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range255 {R J : Nat}
    (hR : 255 ≤ R ∧ R < 263) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range255Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range255Keys erdos1011PriceS10A5L9Range255Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range255
