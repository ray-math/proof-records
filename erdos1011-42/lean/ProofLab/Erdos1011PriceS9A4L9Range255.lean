import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range255Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range255Table : List Erdos1011PriceWitness := [
  ⟨255, 1, 3, 1, 29⟩,
  ⟨255, 2, 3, 3, 30⟩,
  ⟨255, 4, 3, 3, 30⟩,
  ⟨255, 5, 3, 3, 49⟩,
  ⟨255, 8, 3, 3, 30⟩,
  ⟨255, 9, 3, 3, 49⟩,
  ⟨255, 10, 3, 5, 51⟩,
  ⟨255, 16, 3, 3, 30⟩,
  ⟨255, 17, 3, 3, 49⟩,
  ⟨255, 18, 3, 4, 51⟩,
  ⟨255, 20, 3, 4, 51⟩,
  ⟨255, 21, 3, 5, 66⟩,
  ⟨255, 32, 3, 3, 30⟩,
  ⟨255, 33, 3, 3, 49⟩,
  ⟨255, 34, 3, 4, 51⟩,
  ⟨255, 36, 3, 4, 50⟩,
  ⟨255, 37, 3, 4, 66⟩,
  ⟨255, 40, 3, 4, 51⟩,
  ⟨255, 41, 3, 5, 66⟩,
  ⟨255, 42, 2, 6, 64⟩,
  ⟨255, 64, 3, 3, 30⟩,
  ⟨255, 65, 3, 3, 49⟩,
  ⟨255, 66, 2, 6, 50⟩,
  ⟨255, 68, 3, 4, 51⟩,
  ⟨255, 69, 2, 6, 66⟩,
  ⟨255, 72, 3, 4, 51⟩,
  ⟨255, 73, 2, 4, 64⟩,
  ⟨255, 74, 2, 6, 60⟩,
  ⟨255, 80, 3, 5, 51⟩,
  ⟨255, 81, 2, 6, 66⟩,
  ⟨255, 82, 2, 6, 60⟩,
  ⟨255, 84, 2, 6, 64⟩,
  ⟨255, 85, 2, 6, 74⟩,
  ⟨255, 128, 3, 1, 29⟩,
  ⟨255, 129, 3, 3, 49⟩,
  ⟨255, 130, 3, 3, 49⟩,
  ⟨255, 132, 3, 3, 49⟩,
  ⟨255, 133, 3, 4, 66⟩,
  ⟨255, 136, 3, 3, 49⟩,
  ⟨255, 137, 3, 4, 65⟩,
  ⟨255, 138, 2, 6, 66⟩,
  ⟨255, 144, 3, 3, 49⟩,
  ⟨255, 145, 3, 4, 65⟩,
  ⟨255, 146, 2, 4, 64⟩,
  ⟨255, 148, 3, 5, 66⟩,
  ⟨255, 149, 3, 6, 78⟩,
  ⟨255, 160, 3, 3, 49⟩,
  ⟨255, 161, 3, 4, 66⟩,
  ⟨255, 162, 2, 6, 66⟩,
  ⟨255, 164, 3, 4, 66⟩,
  ⟨255, 165, 3, 6, 78⟩,
  ⟨255, 168, 3, 5, 66⟩,
  ⟨255, 169, 3, 6, 78⟩,
  ⟨255, 170, 2, 6, 74⟩,
  ⟨256, 256, 0, 8, 8⟩,
  ⟨257, 1, 8, 8, 16⟩,
  ⟨257, 256, 8, 8, 16⟩,
  ⟨258, 2, 6, 6, 16⟩,
  ⟨258, 256, 6, 6, 16⟩,
  ⟨258, 258, 0, 8, 16⟩,
  ⟨259, 1, 6, 8, 24⟩,
  ⟨259, 2, 8, 6, 24⟩,
  ⟨259, 256, 8, 6, 24⟩,
  ⟨259, 258, 8, 8, 32⟩,
  ⟨260, 4, 8, 8, 16⟩,
  ⟨260, 256, 8, 8, 16⟩,
  ⟨260, 260, 0, 8, 16⟩,
  ⟨261, 1, 8, 6, 24⟩,
  ⟨261, 4, 8, 6, 22⟩,
  ⟨261, 5, 8, 8, 32⟩,
  ⟨261, 256, 6, 8, 22⟩,
  ⟨261, 260, 6, 8, 30⟩,
  ⟨262, 2, 8, 6, 24⟩,
  ⟨262, 4, 6, 8, 22⟩,
  ⟨262, 256, 8, 6, 22⟩,
  ⟨262, 258, 8, 8, 32⟩,
  ⟨262, 260, 6, 8, 30⟩]

theorem erdos1011PriceS9A4L9Range255Keys : erdos1011PriceS9A4L9Range255Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range255Domain 255 8 := by decide +kernel

theorem erdos1011PriceS9A4L9Range255Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range255Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range255 {R J : Nat}
    (hR : 255 ≤ R ∧ R < 263) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range255Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range255Keys erdos1011PriceS9A4L9Range255Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range255
