import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange731Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange731Table : List Erdos1011PriceWitness := [
  ⟨731, 1, 6, 6, 52⟩,
  ⟨731, 2, 6, 4, 52⟩,
  ⟨731, 8, 6, 4, 52⟩,
  ⟨731, 9, 6, 6, 84⟩,
  ⟨731, 10, 6, 6, 84⟩,
  ⟨731, 16, 6, 6, 52⟩,
  ⟨731, 18, 6, 6, 84⟩,
  ⟨731, 64, 6, 6, 52⟩,
  ⟨731, 65, 6, 8, 84⟩,
  ⟨731, 66, 6, 6, 84⟩,
  ⟨731, 72, 6, 6, 84⟩,
  ⟨731, 73, 6, 8, 106⟩,
  ⟨731, 74, 6, 8, 106⟩,
  ⟨731, 80, 6, 8, 84⟩,
  ⟨731, 82, 6, 8, 106⟩,
  ⟨731, 128, 6, 6, 52⟩,
  ⟨731, 129, 6, 8, 84⟩,
  ⟨731, 130, 6, 6, 84⟩,
  ⟨731, 136, 6, 6, 84⟩,
  ⟨731, 137, 6, 8, 106⟩,
  ⟨731, 138, 6, 8, 106⟩,
  ⟨731, 144, 6, 8, 84⟩,
  ⟨731, 146, 6, 8, 106⟩,
  ⟨731, 192, 6, 8, 84⟩,
  ⟨731, 193, 4, 10, 106⟩,
  ⟨731, 194, 6, 8, 106⟩,
  ⟨731, 200, 6, 8, 106⟩,
  ⟨731, 201, 4, 10, 116⟩,
  ⟨731, 202, 5, 10, 120⟩,
  ⟨731, 208, 4, 10, 106⟩,
  ⟨731, 210, 4, 10, 116⟩,
  ⟨731, 512, 6, 6, 52⟩,
  ⟨731, 513, 6, 8, 84⟩,
  ⟨731, 514, 6, 6, 84⟩,
  ⟨731, 520, 6, 6, 84⟩,
  ⟨731, 521, 6, 8, 106⟩,
  ⟨731, 522, 6, 8, 106⟩,
  ⟨731, 528, 6, 8, 84⟩,
  ⟨731, 530, 6, 8, 106⟩,
  ⟨731, 576, 6, 8, 84⟩,
  ⟨731, 577, 4, 10, 106⟩,
  ⟨731, 578, 6, 8, 106⟩,
  ⟨731, 584, 6, 8, 106⟩,
  ⟨731, 585, 4, 10, 116⟩,
  ⟨731, 586, 5, 10, 120⟩,
  ⟨731, 592, 4, 10, 106⟩,
  ⟨731, 594, 4, 10, 116⟩,
  ⟨731, 640, 6, 8, 84⟩,
  ⟨731, 641, 4, 10, 106⟩,
  ⟨731, 642, 6, 8, 106⟩,
  ⟨731, 648, 6, 8, 106⟩,
  ⟨731, 649, 4, 10, 116⟩,
  ⟨731, 650, 5, 10, 120⟩,
  ⟨731, 656, 4, 10, 106⟩,
  ⟨731, 658, 4, 10, 116⟩,
  ⟨731, 704, 4, 10, 104⟩,
  ⟨731, 705, 4, 12, 110⟩,
  ⟨731, 706, 4, 10, 114⟩,
  ⟨731, 712, 4, 10, 114⟩,
  ⟨731, 713, 4, 12, 112⟩,
  ⟨731, 714, 4, 12, 120⟩,
  ⟨731, 720, 4, 12, 110⟩,
  ⟨731, 722, 4, 12, 112⟩]

theorem erdos1011PriceS10A6L5StarRange731Keys : erdos1011PriceS10A6L5StarRange731Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange731Domain 731 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange731Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange731Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange731 {R J : Nat}
    (hR : 731 ≤ R ∧ R < 732) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange731Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange731Keys erdos1011PriceS10A6L5StarRange731Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange731
