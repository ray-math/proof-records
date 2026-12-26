import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange202Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange202Table : List Erdos1011PriceWitness := [
  ⟨202, 2, 10, 8, 48⟩,
  ⟨202, 8, 10, 8, 48⟩,
  ⟨202, 10, 10, 10, 68⟩,
  ⟨202, 64, 10, 12, 46⟩,
  ⟨202, 66, 10, 12, 68⟩,
  ⟨202, 72, 10, 12, 68⟩,
  ⟨202, 74, 10, 12, 70⟩,
  ⟨202, 128, 10, 12, 46⟩,
  ⟨202, 130, 10, 12, 68⟩,
  ⟨202, 136, 10, 12, 68⟩,
  ⟨202, 138, 10, 12, 70⟩,
  ⟨202, 192, 8, 12, 64⟩,
  ⟨202, 194, 8, 12, 68⟩,
  ⟨202, 200, 8, 12, 68⟩,
  ⟨202, 202, 0, 14, 56⟩,
  ⟨203, 1, 10, 8, 54⟩,
  ⟨203, 2, 10, 8, 54⟩,
  ⟨203, 8, 10, 6, 52⟩,
  ⟨203, 9, 10, 8, 84⟩,
  ⟨203, 10, 10, 8, 84⟩,
  ⟨203, 64, 10, 10, 54⟩,
  ⟨203, 65, 10, 10, 86⟩,
  ⟨203, 66, 10, 10, 86⟩,
  ⟨203, 72, 10, 10, 84⟩,
  ⟨203, 73, 10, 10, 98⟩,
  ⟨203, 74, 10, 10, 98⟩,
  ⟨203, 128, 10, 10, 54⟩,
  ⟨203, 129, 10, 10, 86⟩,
  ⟨203, 130, 10, 10, 86⟩,
  ⟨203, 136, 10, 10, 84⟩,
  ⟨203, 137, 10, 10, 98⟩,
  ⟨203, 138, 10, 10, 98⟩,
  ⟨203, 192, 8, 12, 78⟩,
  ⟨203, 193, 6, 12, 90⟩,
  ⟨203, 194, 6, 12, 90⟩,
  ⟨203, 200, 8, 12, 90⟩,
  ⟨203, 201, 8, 12, 88⟩,
  ⟨203, 202, 8, 12, 88⟩,
  ⟨204, 4, 10, 10, 44⟩,
  ⟨204, 8, 10, 10, 44⟩,
  ⟨204, 64, 10, 10, 44⟩,
  ⟨204, 68, 10, 12, 66⟩,
  ⟨204, 72, 10, 12, 66⟩,
  ⟨204, 128, 10, 10, 44⟩,
  ⟨204, 132, 10, 12, 66⟩,
  ⟨204, 136, 10, 12, 66⟩,
  ⟨204, 192, 8, 12, 66⟩,
  ⟨204, 196, 8, 12, 70⟩,
  ⟨204, 200, 8, 12, 70⟩,
  ⟨205, 1, 10, 6, 52⟩,
  ⟨205, 4, 10, 8, 54⟩,
  ⟨205, 5, 10, 8, 84⟩,
  ⟨205, 8, 10, 8, 54⟩,
  ⟨205, 9, 10, 8, 84⟩,
  ⟨205, 64, 10, 10, 54⟩,
  ⟨205, 65, 10, 10, 84⟩,
  ⟨205, 68, 10, 10, 86⟩,
  ⟨205, 69, 10, 10, 98⟩,
  ⟨205, 72, 10, 10, 86⟩,
  ⟨205, 73, 10, 10, 98⟩,
  ⟨205, 128, 10, 10, 54⟩,
  ⟨205, 129, 10, 10, 84⟩,
  ⟨205, 132, 10, 10, 86⟩,
  ⟨205, 133, 10, 10, 98⟩,
  ⟨205, 136, 10, 10, 86⟩,
  ⟨205, 137, 10, 10, 98⟩,
  ⟨205, 192, 8, 12, 78⟩,
  ⟨205, 193, 8, 12, 90⟩,
  ⟨205, 196, 6, 12, 90⟩,
  ⟨205, 197, 8, 12, 88⟩,
  ⟨205, 200, 6, 12, 90⟩,
  ⟨205, 201, 8, 12, 88⟩]

theorem erdos1011PriceS10A7L5EdgeRange202Keys : erdos1011PriceS10A7L5EdgeRange202Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange202Domain 202 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange202Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange202Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange202 {R J : Nat}
    (hR : 202 ≤ R ∧ R < 206) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange202Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange202Keys erdos1011PriceS10A7L5EdgeRange202Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange202
