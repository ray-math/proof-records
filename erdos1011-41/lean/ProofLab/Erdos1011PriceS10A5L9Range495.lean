import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range495Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range495Table : List Erdos1011PriceWitness := [
  ⟨495, 1, 4, 4, 44⟩,
  ⟨495, 2, 4, 4, 44⟩,
  ⟨495, 4, 4, 4, 44⟩,
  ⟨495, 5, 4, 6, 70⟩,
  ⟨495, 8, 4, 2, 44⟩,
  ⟨495, 9, 4, 4, 70⟩,
  ⟨495, 10, 4, 4, 70⟩,
  ⟨495, 32, 4, 2, 44⟩,
  ⟨495, 33, 4, 4, 70⟩,
  ⟨495, 34, 4, 4, 70⟩,
  ⟨495, 36, 4, 4, 70⟩,
  ⟨495, 37, 4, 6, 90⟩,
  ⟨495, 40, 4, 4, 70⟩,
  ⟨495, 41, 4, 6, 90⟩,
  ⟨495, 42, 4, 6, 90⟩,
  ⟨495, 64, 4, 4, 44⟩,
  ⟨495, 65, 4, 6, 70⟩,
  ⟨495, 66, 4, 6, 70⟩,
  ⟨495, 68, 4, 6, 70⟩,
  ⟨495, 69, 3, 8, 92⟩,
  ⟨495, 72, 4, 4, 70⟩,
  ⟨495, 73, 4, 6, 90⟩,
  ⟨495, 74, 4, 6, 90⟩,
  ⟨495, 128, 4, 4, 44⟩,
  ⟨495, 129, 4, 6, 70⟩,
  ⟨495, 130, 4, 6, 70⟩,
  ⟨495, 132, 4, 6, 70⟩,
  ⟨495, 133, 4, 8, 92⟩,
  ⟨495, 136, 4, 4, 70⟩,
  ⟨495, 137, 4, 6, 90⟩,
  ⟨495, 138, 4, 6, 90⟩,
  ⟨495, 160, 4, 4, 70⟩,
  ⟨495, 161, 4, 6, 90⟩,
  ⟨495, 162, 4, 6, 90⟩,
  ⟨495, 164, 4, 6, 90⟩,
  ⟨495, 165, 4, 8, 106⟩,
  ⟨495, 168, 4, 6, 90⟩,
  ⟨495, 169, 4, 8, 106⟩,
  ⟨495, 170, 4, 8, 106⟩,
  ⟨495, 256, 4, 4, 44⟩,
  ⟨495, 258, 4, 6, 70⟩,
  ⟨495, 260, 4, 6, 70⟩,
  ⟨495, 264, 4, 4, 70⟩,
  ⟨495, 266, 4, 6, 90⟩,
  ⟨495, 288, 4, 4, 70⟩,
  ⟨495, 290, 4, 6, 90⟩,
  ⟨495, 292, 4, 6, 90⟩,
  ⟨495, 296, 4, 6, 90⟩,
  ⟨495, 298, 4, 8, 106⟩,
  ⟨495, 320, 4, 6, 70⟩,
  ⟨495, 322, 4, 8, 92⟩,
  ⟨495, 324, 3, 8, 92⟩,
  ⟨495, 328, 4, 6, 90⟩,
  ⟨495, 330, 4, 8, 106⟩,
  ⟨496, 16, 8, 6, 40⟩,
  ⟨496, 32, 8, 8, 40⟩,
  ⟨496, 64, 8, 8, 40⟩,
  ⟨496, 80, 8, 8, 66⟩,
  ⟨496, 128, 8, 8, 40⟩,
  ⟨496, 144, 8, 8, 66⟩,
  ⟨496, 160, 6, 10, 66⟩,
  ⟨496, 256, 8, 6, 40⟩,
  ⟨496, 272, 8, 8, 64⟩,
  ⟨496, 288, 8, 8, 66⟩,
  ⟨496, 320, 8, 8, 66⟩,
  ⟨496, 336, 6, 10, 78⟩]

theorem erdos1011PriceS10A5L9Range495Keys : erdos1011PriceS10A5L9Range495Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range495Domain 495 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range495Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range495Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range495 {R J : Nat}
    (hR : 495 ≤ R ∧ R < 497) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range495Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range495Keys erdos1011PriceS10A5L9Range495Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range495
