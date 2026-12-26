import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range509Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range509Table : List Erdos1011PriceWitness := [
  ⟨509, 1, 3, 1, 29⟩,
  ⟨509, 4, 3, 1, 29⟩,
  ⟨509, 5, 3, 3, 49⟩,
  ⟨509, 8, 3, 3, 30⟩,
  ⟨509, 9, 3, 3, 49⟩,
  ⟨509, 16, 3, 3, 30⟩,
  ⟨509, 17, 3, 3, 49⟩,
  ⟨509, 20, 3, 3, 49⟩,
  ⟨509, 21, 3, 4, 66⟩,
  ⟨509, 32, 3, 3, 30⟩,
  ⟨509, 33, 3, 3, 49⟩,
  ⟨509, 36, 3, 3, 49⟩,
  ⟨509, 37, 3, 4, 65⟩,
  ⟨509, 40, 3, 5, 51⟩,
  ⟨509, 41, 2, 6, 66⟩,
  ⟨509, 64, 3, 3, 30⟩,
  ⟨509, 65, 3, 3, 49⟩,
  ⟨509, 68, 3, 3, 49⟩,
  ⟨509, 69, 3, 4, 65⟩,
  ⟨509, 72, 3, 4, 51⟩,
  ⟨509, 73, 2, 4, 64⟩,
  ⟨509, 80, 3, 4, 51⟩,
  ⟨509, 81, 3, 5, 66⟩,
  ⟨509, 84, 3, 5, 66⟩,
  ⟨509, 85, 3, 6, 78⟩,
  ⟨509, 128, 3, 3, 30⟩,
  ⟨509, 129, 3, 3, 49⟩,
  ⟨509, 132, 3, 3, 49⟩,
  ⟨509, 133, 3, 4, 66⟩,
  ⟨509, 136, 3, 4, 51⟩,
  ⟨509, 137, 2, 6, 66⟩,
  ⟨509, 144, 3, 4, 50⟩,
  ⟨509, 145, 3, 4, 66⟩,
  ⟨509, 148, 3, 4, 66⟩,
  ⟨509, 149, 3, 6, 78⟩,
  ⟨509, 160, 3, 4, 51⟩,
  ⟨509, 161, 3, 5, 66⟩,
  ⟨509, 164, 3, 5, 66⟩,
  ⟨509, 165, 3, 6, 78⟩,
  ⟨509, 168, 2, 6, 64⟩,
  ⟨509, 169, 2, 6, 74⟩,
  ⟨509, 256, 3, 3, 30⟩,
  ⟨509, 260, 3, 3, 49⟩,
  ⟨509, 264, 2, 6, 50⟩,
  ⟨509, 272, 3, 4, 51⟩,
  ⟨509, 276, 2, 6, 66⟩,
  ⟨509, 288, 3, 4, 51⟩,
  ⟨509, 292, 2, 4, 64⟩,
  ⟨509, 296, 2, 6, 60⟩,
  ⟨509, 320, 3, 5, 51⟩,
  ⟨509, 324, 2, 6, 66⟩,
  ⟨509, 328, 2, 6, 60⟩,
  ⟨509, 336, 2, 6, 64⟩,
  ⟨509, 340, 2, 6, 74⟩]

theorem erdos1011PriceS9A4L9Range509Keys : erdos1011PriceS9A4L9Range509Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range509Domain 509 1 := by decide +kernel

theorem erdos1011PriceS9A4L9Range509Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range509Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range509 {R J : Nat}
    (hR : 509 ≤ R ∧ R < 510) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range509Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range509Keys erdos1011PriceS9A4L9Range509Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range509
