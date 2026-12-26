import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange746Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange746Table : List Erdos1011PriceWitness := [
  ⟨746, 2, 8, 4, 46⟩,
  ⟨746, 8, 8, 4, 46⟩,
  ⟨746, 10, 6, 6, 76⟩,
  ⟨746, 32, 8, 8, 48⟩,
  ⟨746, 34, 6, 8, 76⟩,
  ⟨746, 40, 6, 8, 76⟩,
  ⟨746, 42, 6, 8, 90⟩,
  ⟨746, 64, 8, 8, 48⟩,
  ⟨746, 66, 6, 8, 76⟩,
  ⟨746, 72, 6, 8, 76⟩,
  ⟨746, 74, 6, 8, 90⟩,
  ⟨746, 96, 6, 8, 76⟩,
  ⟨746, 98, 6, 8, 92⟩,
  ⟨746, 104, 6, 8, 92⟩,
  ⟨746, 106, 6, 10, 96⟩,
  ⟨746, 128, 8, 8, 48⟩,
  ⟨746, 130, 6, 8, 76⟩,
  ⟨746, 136, 6, 8, 76⟩,
  ⟨746, 138, 6, 8, 90⟩,
  ⟨746, 160, 6, 8, 76⟩,
  ⟨746, 162, 6, 8, 92⟩,
  ⟨746, 168, 6, 8, 92⟩,
  ⟨746, 170, 6, 10, 96⟩,
  ⟨746, 192, 6, 8, 76⟩,
  ⟨746, 194, 6, 8, 92⟩,
  ⟨746, 200, 6, 8, 92⟩,
  ⟨746, 202, 6, 10, 96⟩,
  ⟨746, 224, 4, 10, 92⟩,
  ⟨746, 226, 4, 10, 98⟩,
  ⟨746, 232, 4, 10, 98⟩,
  ⟨746, 234, 6, 10, 94⟩,
  ⟨746, 512, 8, 8, 48⟩,
  ⟨746, 514, 6, 8, 76⟩,
  ⟨746, 520, 6, 8, 76⟩,
  ⟨746, 522, 6, 8, 90⟩,
  ⟨746, 544, 6, 8, 76⟩,
  ⟨746, 546, 6, 8, 92⟩,
  ⟨746, 552, 6, 8, 92⟩,
  ⟨746, 554, 6, 10, 96⟩,
  ⟨746, 576, 6, 8, 76⟩,
  ⟨746, 578, 6, 8, 92⟩,
  ⟨746, 584, 6, 8, 92⟩,
  ⟨746, 586, 6, 10, 96⟩,
  ⟨746, 608, 4, 10, 92⟩,
  ⟨746, 610, 4, 10, 98⟩,
  ⟨746, 616, 4, 10, 98⟩,
  ⟨746, 618, 6, 10, 94⟩,
  ⟨746, 640, 6, 8, 76⟩,
  ⟨746, 642, 6, 8, 92⟩,
  ⟨746, 648, 6, 8, 92⟩,
  ⟨746, 650, 6, 10, 96⟩,
  ⟨746, 672, 4, 10, 92⟩,
  ⟨746, 674, 4, 10, 98⟩,
  ⟨746, 680, 4, 10, 98⟩,
  ⟨746, 682, 6, 10, 94⟩,
  ⟨746, 704, 4, 10, 92⟩,
  ⟨746, 706, 4, 10, 98⟩,
  ⟨746, 712, 4, 10, 98⟩,
  ⟨746, 714, 6, 10, 94⟩,
  ⟨746, 736, 2, 12, 86⟩,
  ⟨746, 738, 2, 12, 84⟩,
  ⟨746, 744, 2, 12, 84⟩,
  ⟨746, 746, 0, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange746Keys : erdos1011PriceS10A7L5EdgeRange746Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange746Domain 746 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange746Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange746Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange746 {R J : Nat}
    (hR : 746 ≤ R ∧ R < 747) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange746Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange746Keys erdos1011PriceS10A7L5EdgeRange746Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange746
