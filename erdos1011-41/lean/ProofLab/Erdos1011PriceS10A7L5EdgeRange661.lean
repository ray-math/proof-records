import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange661Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange661Table : List Erdos1011PriceWitness := [
  ⟨661, 1, 10, 8, 54⟩,
  ⟨661, 4, 10, 6, 52⟩,
  ⟨661, 5, 10, 8, 84⟩,
  ⟨661, 16, 10, 8, 54⟩,
  ⟨661, 20, 10, 8, 84⟩,
  ⟨661, 128, 10, 10, 54⟩,
  ⟨661, 129, 10, 10, 86⟩,
  ⟨661, 132, 10, 10, 84⟩,
  ⟨661, 133, 10, 10, 98⟩,
  ⟨661, 144, 10, 10, 86⟩,
  ⟨661, 148, 10, 10, 98⟩,
  ⟨661, 512, 10, 10, 54⟩,
  ⟨661, 513, 10, 10, 86⟩,
  ⟨661, 516, 10, 10, 84⟩,
  ⟨661, 517, 10, 10, 98⟩,
  ⟨661, 528, 10, 10, 86⟩,
  ⟨661, 532, 10, 10, 98⟩,
  ⟨661, 640, 8, 12, 78⟩,
  ⟨661, 641, 6, 12, 90⟩,
  ⟨661, 644, 8, 12, 90⟩,
  ⟨661, 645, 8, 12, 88⟩,
  ⟨661, 656, 6, 12, 90⟩,
  ⟨661, 660, 8, 12, 88⟩,
  ⟨662, 2, 10, 8, 54⟩,
  ⟨662, 4, 10, 8, 54⟩,
  ⟨662, 16, 10, 6, 52⟩,
  ⟨662, 18, 10, 8, 84⟩,
  ⟨662, 20, 10, 8, 84⟩,
  ⟨662, 128, 10, 10, 54⟩,
  ⟨662, 130, 10, 10, 86⟩,
  ⟨662, 132, 10, 10, 86⟩,
  ⟨662, 144, 10, 10, 84⟩,
  ⟨662, 146, 10, 10, 98⟩,
  ⟨662, 148, 10, 10, 98⟩,
  ⟨662, 512, 10, 10, 54⟩,
  ⟨662, 514, 10, 10, 86⟩,
  ⟨662, 516, 10, 10, 86⟩,
  ⟨662, 528, 10, 10, 84⟩,
  ⟨662, 530, 10, 10, 98⟩,
  ⟨662, 532, 10, 10, 98⟩,
  ⟨662, 640, 8, 12, 78⟩,
  ⟨662, 642, 6, 12, 90⟩,
  ⟨662, 644, 6, 12, 90⟩,
  ⟨662, 656, 8, 12, 90⟩,
  ⟨662, 658, 8, 12, 88⟩,
  ⟨662, 660, 8, 12, 88⟩,
  ⟨663, 1, 8, 8, 56⟩,
  ⟨663, 2, 8, 8, 56⟩,
  ⟨663, 4, 8, 6, 56⟩,
  ⟨663, 5, 8, 8, 90⟩,
  ⟨663, 16, 8, 6, 56⟩,
  ⟨663, 18, 8, 8, 90⟩,
  ⟨663, 20, 8, 8, 90⟩,
  ⟨663, 128, 8, 8, 56⟩,
  ⟨663, 129, 8, 10, 90⟩,
  ⟨663, 130, 8, 10, 90⟩,
  ⟨663, 132, 8, 8, 90⟩,
  ⟨663, 133, 8, 10, 110⟩,
  ⟨663, 144, 8, 8, 90⟩,
  ⟨663, 146, 8, 10, 110⟩,
  ⟨663, 148, 8, 10, 110⟩,
  ⟨663, 512, 8, 8, 56⟩,
  ⟨663, 513, 8, 10, 90⟩,
  ⟨663, 514, 8, 10, 90⟩,
  ⟨663, 516, 8, 8, 90⟩,
  ⟨663, 517, 8, 10, 110⟩,
  ⟨663, 528, 8, 8, 90⟩,
  ⟨663, 530, 8, 10, 110⟩,
  ⟨663, 532, 8, 10, 110⟩,
  ⟨663, 640, 8, 10, 90⟩,
  ⟨663, 641, 6, 12, 108⟩,
  ⟨663, 642, 6, 12, 108⟩,
  ⟨663, 644, 8, 10, 110⟩,
  ⟨663, 645, 6, 12, 114⟩,
  ⟨663, 656, 8, 10, 110⟩,
  ⟨663, 658, 6, 12, 114⟩,
  ⟨663, 660, 8, 12, 118⟩]

theorem erdos1011PriceS10A7L5EdgeRange661Keys : erdos1011PriceS10A7L5EdgeRange661Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange661Domain 661 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange661Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange661Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange661 {R J : Nat}
    (hR : 661 ≤ R ∧ R < 664) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange661Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange661Keys erdos1011PriceS10A7L5EdgeRange661Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange661
