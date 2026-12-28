import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range507Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range507Table : List Erdos1011PriceWitness := [
  ⟨507, 1, 3, 3, 30⟩,
  ⟨507, 2, 3, 1, 29⟩,
  ⟨507, 8, 3, 1, 29⟩,
  ⟨507, 9, 3, 3, 49⟩,
  ⟨507, 10, 3, 3, 49⟩,
  ⟨507, 16, 3, 3, 30⟩,
  ⟨507, 17, 2, 6, 50⟩,
  ⟨507, 18, 3, 3, 49⟩,
  ⟨507, 32, 3, 3, 30⟩,
  ⟨507, 33, 3, 4, 51⟩,
  ⟨507, 34, 3, 3, 49⟩,
  ⟨507, 40, 3, 3, 49⟩,
  ⟨507, 41, 2, 6, 66⟩,
  ⟨507, 42, 3, 4, 66⟩,
  ⟨507, 64, 3, 3, 30⟩,
  ⟨507, 65, 3, 4, 51⟩,
  ⟨507, 66, 3, 3, 49⟩,
  ⟨507, 72, 3, 3, 49⟩,
  ⟨507, 73, 2, 4, 64⟩,
  ⟨507, 74, 3, 4, 65⟩,
  ⟨507, 80, 3, 5, 51⟩,
  ⟨507, 81, 2, 6, 60⟩,
  ⟨507, 82, 2, 6, 66⟩,
  ⟨507, 128, 3, 3, 30⟩,
  ⟨507, 129, 3, 5, 51⟩,
  ⟨507, 130, 3, 3, 49⟩,
  ⟨507, 136, 3, 3, 49⟩,
  ⟨507, 137, 2, 6, 66⟩,
  ⟨507, 138, 3, 4, 65⟩,
  ⟨507, 144, 3, 4, 51⟩,
  ⟨507, 145, 2, 6, 60⟩,
  ⟨507, 146, 2, 4, 64⟩,
  ⟨507, 160, 3, 4, 51⟩,
  ⟨507, 161, 2, 6, 64⟩,
  ⟨507, 162, 3, 5, 66⟩,
  ⟨507, 168, 3, 5, 66⟩,
  ⟨507, 169, 2, 6, 74⟩,
  ⟨507, 170, 3, 6, 78⟩,
  ⟨507, 256, 3, 3, 30⟩,
  ⟨507, 258, 3, 3, 49⟩,
  ⟨507, 264, 3, 3, 49⟩,
  ⟨507, 266, 3, 4, 66⟩,
  ⟨507, 272, 3, 4, 51⟩,
  ⟨507, 274, 2, 6, 66⟩,
  ⟨507, 288, 3, 4, 50⟩,
  ⟨507, 290, 3, 4, 66⟩,
  ⟨507, 296, 3, 4, 66⟩,
  ⟨507, 298, 3, 6, 78⟩,
  ⟨507, 320, 3, 4, 51⟩,
  ⟨507, 322, 3, 5, 66⟩,
  ⟨507, 328, 3, 5, 66⟩,
  ⟨507, 330, 3, 6, 78⟩,
  ⟨507, 336, 2, 6, 64⟩,
  ⟨507, 338, 2, 6, 74⟩]

theorem erdos1011PriceS9A4L9Range507Keys : erdos1011PriceS9A4L9Range507Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range507Domain 507 1 := by decide +kernel

theorem erdos1011PriceS9A4L9Range507Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range507Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range507 {R J : Nat}
    (hR : 507 ≤ R ∧ R < 508) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range507Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range507Keys erdos1011PriceS9A4L9Range507Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range507
