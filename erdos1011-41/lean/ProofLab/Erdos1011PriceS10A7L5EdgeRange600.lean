import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange600Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange600Table : List Erdos1011PriceWitness := [
  ⟨600, 8, 10, 10, 44⟩,
  ⟨600, 16, 10, 10, 44⟩,
  ⟨600, 64, 10, 10, 44⟩,
  ⟨600, 72, 10, 12, 66⟩,
  ⟨600, 80, 10, 12, 66⟩,
  ⟨600, 512, 10, 10, 44⟩,
  ⟨600, 520, 10, 12, 66⟩,
  ⟨600, 528, 10, 12, 66⟩,
  ⟨600, 576, 8, 12, 66⟩,
  ⟨600, 584, 8, 12, 70⟩,
  ⟨600, 592, 8, 12, 70⟩,
  ⟨601, 1, 10, 8, 50⟩,
  ⟨601, 8, 10, 8, 50⟩,
  ⟨601, 9, 8, 10, 80⟩,
  ⟨601, 16, 10, 10, 50⟩,
  ⟨601, 64, 10, 10, 50⟩,
  ⟨601, 65, 8, 10, 80⟩,
  ⟨601, 72, 8, 10, 80⟩,
  ⟨601, 73, 8, 10, 92⟩,
  ⟨601, 80, 8, 10, 80⟩,
  ⟨601, 512, 10, 10, 50⟩,
  ⟨601, 513, 8, 10, 80⟩,
  ⟨601, 520, 8, 10, 80⟩,
  ⟨601, 521, 8, 10, 92⟩,
  ⟨601, 528, 8, 10, 80⟩,
  ⟨601, 576, 8, 10, 80⟩,
  ⟨601, 577, 8, 12, 92⟩,
  ⟨601, 584, 8, 12, 92⟩,
  ⟨601, 585, 8, 12, 90⟩,
  ⟨601, 592, 8, 12, 92⟩,
  ⟨602, 2, 10, 6, 52⟩,
  ⟨602, 8, 10, 8, 54⟩,
  ⟨602, 10, 10, 8, 84⟩,
  ⟨602, 16, 10, 8, 54⟩,
  ⟨602, 18, 10, 8, 84⟩,
  ⟨602, 64, 10, 10, 54⟩,
  ⟨602, 66, 10, 10, 84⟩,
  ⟨602, 72, 10, 10, 86⟩,
  ⟨602, 74, 10, 10, 98⟩,
  ⟨602, 80, 10, 10, 86⟩,
  ⟨602, 82, 10, 10, 98⟩,
  ⟨602, 512, 10, 10, 54⟩,
  ⟨602, 514, 10, 10, 84⟩,
  ⟨602, 520, 10, 10, 86⟩,
  ⟨602, 522, 10, 10, 98⟩,
  ⟨602, 528, 10, 10, 86⟩,
  ⟨602, 530, 10, 10, 98⟩,
  ⟨602, 576, 8, 12, 78⟩,
  ⟨602, 578, 8, 12, 90⟩,
  ⟨602, 584, 6, 12, 90⟩,
  ⟨602, 586, 8, 12, 88⟩,
  ⟨602, 592, 6, 12, 90⟩,
  ⟨602, 594, 8, 12, 88⟩]

theorem erdos1011PriceS10A7L5EdgeRange600Keys : erdos1011PriceS10A7L5EdgeRange600Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange600Domain 600 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange600Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange600Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange600 {R J : Nat}
    (hR : 600 ≤ R ∧ R < 603) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange600Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange600Keys erdos1011PriceS10A7L5EdgeRange600Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange600
