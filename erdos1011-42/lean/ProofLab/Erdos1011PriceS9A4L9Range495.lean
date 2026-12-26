import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range495Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range495Table : List Erdos1011PriceWitness := [
  ⟨495, 1, 3, 3, 30⟩,
  ⟨495, 2, 3, 3, 30⟩,
  ⟨495, 4, 3, 3, 30⟩,
  ⟨495, 5, 3, 5, 51⟩,
  ⟨495, 8, 3, 1, 29⟩,
  ⟨495, 9, 3, 3, 49⟩,
  ⟨495, 10, 3, 3, 49⟩,
  ⟨495, 32, 3, 1, 29⟩,
  ⟨495, 33, 3, 3, 49⟩,
  ⟨495, 34, 3, 3, 49⟩,
  ⟨495, 36, 3, 3, 49⟩,
  ⟨495, 37, 2, 6, 66⟩,
  ⟨495, 40, 3, 3, 49⟩,
  ⟨495, 41, 3, 4, 65⟩,
  ⟨495, 42, 3, 4, 66⟩,
  ⟨495, 64, 3, 3, 30⟩,
  ⟨495, 65, 3, 4, 51⟩,
  ⟨495, 66, 3, 4, 51⟩,
  ⟨495, 68, 2, 6, 50⟩,
  ⟨495, 69, 2, 6, 60⟩,
  ⟨495, 72, 3, 3, 49⟩,
  ⟨495, 73, 2, 4, 64⟩,
  ⟨495, 74, 2, 6, 66⟩,
  ⟨495, 128, 3, 3, 30⟩,
  ⟨495, 129, 3, 4, 51⟩,
  ⟨495, 130, 3, 4, 50⟩,
  ⟨495, 132, 3, 4, 51⟩,
  ⟨495, 133, 2, 6, 64⟩,
  ⟨495, 136, 3, 3, 49⟩,
  ⟨495, 137, 3, 5, 66⟩,
  ⟨495, 138, 3, 4, 66⟩,
  ⟨495, 160, 3, 3, 49⟩,
  ⟨495, 161, 3, 5, 66⟩,
  ⟨495, 162, 3, 4, 66⟩,
  ⟨495, 164, 2, 6, 66⟩,
  ⟨495, 165, 2, 6, 74⟩,
  ⟨495, 168, 3, 4, 66⟩,
  ⟨495, 169, 3, 6, 78⟩,
  ⟨495, 170, 3, 6, 78⟩,
  ⟨495, 256, 3, 3, 30⟩,
  ⟨495, 258, 3, 4, 51⟩,
  ⟨495, 260, 3, 4, 51⟩,
  ⟨495, 264, 3, 3, 49⟩,
  ⟨495, 266, 3, 5, 66⟩,
  ⟨495, 288, 3, 3, 49⟩,
  ⟨495, 290, 3, 5, 66⟩,
  ⟨495, 292, 2, 4, 64⟩,
  ⟨495, 296, 3, 4, 65⟩,
  ⟨495, 298, 3, 6, 78⟩,
  ⟨495, 320, 3, 5, 51⟩,
  ⟨495, 322, 2, 6, 64⟩,
  ⟨495, 324, 2, 6, 60⟩,
  ⟨495, 328, 2, 6, 66⟩,
  ⟨495, 330, 2, 6, 74⟩,
  ⟨496, 16, 6, 4, 30⟩,
  ⟨496, 32, 6, 6, 30⟩,
  ⟨496, 64, 6, 6, 30⟩,
  ⟨496, 80, 6, 6, 50⟩,
  ⟨496, 128, 6, 6, 30⟩,
  ⟨496, 144, 6, 6, 50⟩,
  ⟨496, 160, 4, 8, 50⟩,
  ⟨496, 256, 6, 4, 30⟩,
  ⟨496, 272, 6, 6, 48⟩,
  ⟨496, 288, 6, 6, 50⟩,
  ⟨496, 320, 6, 6, 50⟩,
  ⟨496, 336, 4, 8, 60⟩]

theorem erdos1011PriceS9A4L9Range495Keys : erdos1011PriceS9A4L9Range495Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range495Domain 495 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range495Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range495Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range495 {R J : Nat}
    (hR : 495 ≤ R ∧ R < 497) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range495Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range495Keys erdos1011PriceS9A4L9Range495Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range495
