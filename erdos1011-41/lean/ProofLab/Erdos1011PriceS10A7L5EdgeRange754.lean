import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange754Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange754Table : List Erdos1011PriceWitness := [
  ⟨754, 2, 8, 4, 46⟩,
  ⟨754, 16, 8, 4, 46⟩,
  ⟨754, 18, 6, 6, 76⟩,
  ⟨754, 32, 8, 8, 48⟩,
  ⟨754, 34, 6, 8, 76⟩,
  ⟨754, 48, 6, 8, 76⟩,
  ⟨754, 50, 6, 8, 90⟩,
  ⟨754, 64, 8, 8, 48⟩,
  ⟨754, 66, 6, 8, 76⟩,
  ⟨754, 80, 6, 8, 76⟩,
  ⟨754, 82, 6, 8, 90⟩,
  ⟨754, 96, 6, 8, 76⟩,
  ⟨754, 98, 6, 8, 92⟩,
  ⟨754, 112, 6, 8, 92⟩,
  ⟨754, 114, 6, 10, 96⟩,
  ⟨754, 128, 8, 8, 48⟩,
  ⟨754, 130, 6, 8, 76⟩,
  ⟨754, 144, 6, 8, 76⟩,
  ⟨754, 146, 6, 8, 90⟩,
  ⟨754, 160, 6, 8, 76⟩,
  ⟨754, 162, 6, 8, 92⟩,
  ⟨754, 176, 6, 8, 92⟩,
  ⟨754, 178, 6, 10, 96⟩,
  ⟨754, 192, 6, 8, 76⟩,
  ⟨754, 194, 6, 8, 92⟩,
  ⟨754, 208, 6, 8, 92⟩,
  ⟨754, 210, 6, 10, 96⟩,
  ⟨754, 224, 4, 10, 92⟩,
  ⟨754, 226, 4, 10, 98⟩,
  ⟨754, 240, 4, 10, 98⟩,
  ⟨754, 242, 6, 10, 94⟩,
  ⟨754, 512, 8, 8, 48⟩,
  ⟨754, 514, 6, 8, 76⟩,
  ⟨754, 528, 6, 8, 76⟩,
  ⟨754, 530, 6, 8, 90⟩,
  ⟨754, 544, 6, 8, 76⟩,
  ⟨754, 546, 6, 8, 92⟩,
  ⟨754, 560, 6, 8, 92⟩,
  ⟨754, 562, 6, 10, 96⟩,
  ⟨754, 576, 6, 8, 76⟩,
  ⟨754, 578, 6, 8, 92⟩,
  ⟨754, 592, 6, 8, 92⟩,
  ⟨754, 594, 6, 10, 96⟩,
  ⟨754, 608, 4, 10, 92⟩,
  ⟨754, 610, 4, 10, 98⟩,
  ⟨754, 624, 4, 10, 98⟩,
  ⟨754, 626, 6, 10, 94⟩,
  ⟨754, 640, 6, 8, 76⟩,
  ⟨754, 642, 6, 8, 92⟩,
  ⟨754, 656, 6, 8, 92⟩,
  ⟨754, 658, 6, 10, 96⟩,
  ⟨754, 672, 4, 10, 92⟩,
  ⟨754, 674, 4, 10, 98⟩,
  ⟨754, 688, 4, 10, 98⟩,
  ⟨754, 690, 6, 10, 94⟩,
  ⟨754, 704, 4, 10, 92⟩,
  ⟨754, 706, 4, 10, 98⟩,
  ⟨754, 720, 4, 10, 98⟩,
  ⟨754, 722, 6, 10, 94⟩,
  ⟨754, 736, 2, 12, 86⟩,
  ⟨754, 738, 2, 12, 84⟩,
  ⟨754, 752, 2, 12, 84⟩,
  ⟨754, 754, 0, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange754Keys : erdos1011PriceS10A7L5EdgeRange754Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange754Domain 754 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange754Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange754Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange754 {R J : Nat}
    (hR : 754 ≤ R ∧ R < 755) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange754Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange754Keys erdos1011PriceS10A7L5EdgeRange754Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange754
