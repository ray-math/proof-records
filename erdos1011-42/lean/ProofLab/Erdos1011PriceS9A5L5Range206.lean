import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range206Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range206Table : List Erdos1011PriceWitness := [
  ⟨206, 2, 8, 6, 40⟩,
  ⟨206, 4, 8, 8, 40⟩,
  ⟨206, 8, 8, 6, 40⟩,
  ⟨206, 10, 6, 8, 64⟩,
  ⟨206, 64, 8, 8, 40⟩,
  ⟨206, 66, 6, 8, 64⟩,
  ⟨206, 68, 6, 8, 64⟩,
  ⟨206, 72, 6, 8, 64⟩,
  ⟨206, 74, 6, 8, 74⟩,
  ⟨206, 128, 8, 8, 40⟩,
  ⟨206, 130, 6, 8, 64⟩,
  ⟨206, 132, 6, 8, 64⟩,
  ⟨206, 136, 6, 8, 64⟩,
  ⟨206, 138, 6, 8, 74⟩,
  ⟨206, 192, 6, 8, 64⟩,
  ⟨206, 194, 6, 10, 72⟩,
  ⟨206, 196, 6, 10, 70⟩,
  ⟨206, 200, 6, 10, 72⟩,
  ⟨206, 202, 6, 10, 68⟩,
  ⟨207, 1, 6, 4, 44⟩,
  ⟨207, 2, 6, 6, 44⟩,
  ⟨207, 4, 6, 6, 44⟩,
  ⟨207, 5, 6, 6, 70⟩,
  ⟨207, 8, 6, 4, 44⟩,
  ⟨207, 9, 6, 6, 70⟩,
  ⟨207, 10, 6, 6, 70⟩,
  ⟨207, 64, 6, 6, 44⟩,
  ⟨207, 65, 6, 6, 70⟩,
  ⟨207, 66, 6, 8, 70⟩,
  ⟨207, 68, 6, 8, 70⟩,
  ⟨207, 69, 5, 8, 86⟩,
  ⟨207, 72, 6, 6, 70⟩,
  ⟨207, 73, 6, 8, 86⟩,
  ⟨207, 74, 5, 8, 86⟩,
  ⟨207, 128, 6, 6, 44⟩,
  ⟨207, 129, 6, 6, 70⟩,
  ⟨207, 130, 6, 8, 70⟩,
  ⟨207, 132, 6, 8, 70⟩,
  ⟨207, 133, 5, 8, 86⟩,
  ⟨207, 136, 6, 6, 70⟩,
  ⟨207, 137, 6, 8, 86⟩,
  ⟨207, 138, 5, 8, 86⟩,
  ⟨207, 192, 6, 8, 70⟩,
  ⟨207, 193, 4, 8, 86⟩,
  ⟨207, 194, 4, 10, 80⟩,
  ⟨207, 196, 4, 10, 80⟩,
  ⟨207, 197, 4, 10, 84⟩,
  ⟨207, 200, 4, 8, 86⟩,
  ⟨207, 201, 4, 10, 92⟩,
  ⟨207, 202, 4, 10, 84⟩,
  ⟨208, 16, 10, 8, 28⟩,
  ⟨208, 64, 10, 10, 30⟩,
  ⟨208, 80, 10, 10, 40⟩,
  ⟨208, 128, 10, 10, 30⟩,
  ⟨208, 144, 10, 10, 40⟩,
  ⟨208, 192, 6, 10, 36⟩,
  ⟨208, 208, 0, 10, 30⟩,
  ⟨209, 1, 8, 8, 36⟩,
  ⟨209, 16, 8, 8, 36⟩,
  ⟨209, 64, 8, 8, 36⟩,
  ⟨209, 65, 8, 10, 54⟩,
  ⟨209, 80, 8, 10, 54⟩,
  ⟨209, 128, 8, 8, 36⟩,
  ⟨209, 129, 8, 10, 54⟩,
  ⟨209, 144, 8, 10, 54⟩,
  ⟨209, 192, 6, 10, 52⟩,
  ⟨209, 193, 6, 10, 52⟩,
  ⟨209, 208, 6, 10, 52⟩]

theorem erdos1011PriceS9A5L5Range206Keys : erdos1011PriceS9A5L5Range206Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range206Domain 206 4 := by decide +kernel

theorem erdos1011PriceS9A5L5Range206Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range206Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range206 {R J : Nat}
    (hR : 206 ≤ R ∧ R < 210) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range206Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range206Keys erdos1011PriceS9A5L5Range206Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range206
