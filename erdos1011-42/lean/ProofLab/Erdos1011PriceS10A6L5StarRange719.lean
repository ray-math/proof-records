import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange719Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange719Table : List Erdos1011PriceWitness := [
  ⟨719, 1, 6, 4, 52⟩,
  ⟨719, 2, 6, 6, 52⟩,
  ⟨719, 4, 6, 6, 52⟩,
  ⟨719, 5, 6, 6, 84⟩,
  ⟨719, 8, 6, 4, 52⟩,
  ⟨719, 9, 6, 6, 84⟩,
  ⟨719, 10, 6, 6, 84⟩,
  ⟨719, 64, 6, 6, 52⟩,
  ⟨719, 65, 6, 6, 84⟩,
  ⟨719, 66, 6, 8, 84⟩,
  ⟨719, 68, 6, 8, 84⟩,
  ⟨719, 69, 6, 8, 106⟩,
  ⟨719, 72, 6, 6, 84⟩,
  ⟨719, 73, 6, 8, 106⟩,
  ⟨719, 74, 6, 8, 106⟩,
  ⟨719, 128, 6, 6, 52⟩,
  ⟨719, 129, 6, 6, 84⟩,
  ⟨719, 130, 6, 8, 84⟩,
  ⟨719, 132, 6, 8, 84⟩,
  ⟨719, 133, 6, 8, 106⟩,
  ⟨719, 136, 6, 6, 84⟩,
  ⟨719, 137, 6, 8, 106⟩,
  ⟨719, 138, 6, 8, 106⟩,
  ⟨719, 192, 6, 8, 84⟩,
  ⟨719, 193, 6, 8, 106⟩,
  ⟨719, 194, 4, 10, 106⟩,
  ⟨719, 196, 4, 10, 106⟩,
  ⟨719, 197, 4, 10, 116⟩,
  ⟨719, 200, 6, 8, 106⟩,
  ⟨719, 201, 5, 10, 120⟩,
  ⟨719, 202, 4, 10, 116⟩,
  ⟨719, 512, 6, 6, 52⟩,
  ⟨719, 513, 6, 6, 84⟩,
  ⟨719, 514, 6, 8, 84⟩,
  ⟨719, 516, 6, 8, 84⟩,
  ⟨719, 517, 6, 8, 106⟩,
  ⟨719, 520, 6, 6, 84⟩,
  ⟨719, 521, 6, 8, 106⟩,
  ⟨719, 522, 6, 8, 106⟩,
  ⟨719, 576, 6, 8, 84⟩,
  ⟨719, 577, 6, 8, 106⟩,
  ⟨719, 578, 4, 10, 106⟩,
  ⟨719, 580, 4, 10, 106⟩,
  ⟨719, 581, 4, 10, 116⟩,
  ⟨719, 584, 6, 8, 106⟩,
  ⟨719, 585, 5, 10, 120⟩,
  ⟨719, 586, 4, 10, 116⟩,
  ⟨719, 640, 6, 8, 84⟩,
  ⟨719, 641, 6, 8, 106⟩,
  ⟨719, 642, 4, 10, 106⟩,
  ⟨719, 644, 4, 10, 106⟩,
  ⟨719, 645, 4, 10, 116⟩,
  ⟨719, 648, 6, 8, 106⟩,
  ⟨719, 649, 5, 10, 120⟩,
  ⟨719, 650, 4, 10, 116⟩,
  ⟨719, 704, 4, 10, 104⟩,
  ⟨719, 705, 4, 10, 114⟩,
  ⟨719, 706, 4, 12, 110⟩,
  ⟨719, 708, 4, 12, 110⟩,
  ⟨719, 709, 4, 12, 112⟩,
  ⟨719, 712, 4, 10, 114⟩,
  ⟨719, 713, 4, 12, 120⟩,
  ⟨719, 714, 4, 12, 112⟩,
  ⟨720, 16, 10, 8, 38⟩,
  ⟨720, 64, 10, 10, 40⟩,
  ⟨720, 80, 10, 10, 60⟩,
  ⟨720, 128, 10, 10, 40⟩,
  ⟨720, 144, 10, 10, 60⟩,
  ⟨720, 192, 8, 12, 62⟩,
  ⟨720, 208, 8, 12, 66⟩,
  ⟨720, 512, 10, 10, 40⟩,
  ⟨720, 528, 10, 10, 60⟩,
  ⟨720, 576, 8, 12, 62⟩,
  ⟨720, 592, 8, 12, 66⟩,
  ⟨720, 640, 8, 12, 62⟩,
  ⟨720, 656, 8, 12, 66⟩,
  ⟨720, 704, 6, 12, 58⟩,
  ⟨720, 720, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L5StarRange719Keys : erdos1011PriceS10A6L5StarRange719Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange719Domain 719 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange719Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange719Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange719 {R J : Nat}
    (hR : 719 ≤ R ∧ R < 721) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange719Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange719Keys erdos1011PriceS10A6L5StarRange719Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange719
