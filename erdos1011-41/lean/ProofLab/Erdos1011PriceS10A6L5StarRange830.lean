import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange830Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange830Table : List Erdos1011PriceWitness := [
  ⟨830, 2, 6, 4, 52⟩,
  ⟨830, 4, 6, 6, 52⟩,
  ⟨830, 8, 6, 6, 52⟩,
  ⟨830, 10, 6, 6, 84⟩,
  ⟨830, 16, 6, 4, 52⟩,
  ⟨830, 18, 6, 6, 84⟩,
  ⟨830, 20, 6, 6, 84⟩,
  ⟨830, 32, 6, 6, 52⟩,
  ⟨830, 34, 6, 6, 84⟩,
  ⟨830, 36, 6, 8, 84⟩,
  ⟨830, 40, 6, 8, 84⟩,
  ⟨830, 42, 6, 8, 106⟩,
  ⟨830, 48, 6, 6, 84⟩,
  ⟨830, 50, 6, 8, 106⟩,
  ⟨830, 52, 6, 8, 106⟩,
  ⟨830, 256, 6, 6, 52⟩,
  ⟨830, 258, 6, 6, 84⟩,
  ⟨830, 260, 6, 8, 84⟩,
  ⟨830, 264, 6, 8, 84⟩,
  ⟨830, 266, 6, 8, 106⟩,
  ⟨830, 272, 6, 6, 84⟩,
  ⟨830, 274, 6, 8, 106⟩,
  ⟨830, 276, 6, 8, 106⟩,
  ⟨830, 288, 6, 8, 84⟩,
  ⟨830, 290, 6, 8, 106⟩,
  ⟨830, 292, 4, 10, 106⟩,
  ⟨830, 296, 4, 10, 106⟩,
  ⟨830, 298, 4, 10, 116⟩,
  ⟨830, 304, 6, 8, 106⟩,
  ⟨830, 306, 5, 10, 120⟩,
  ⟨830, 308, 4, 10, 116⟩,
  ⟨830, 512, 6, 6, 52⟩,
  ⟨830, 514, 6, 6, 84⟩,
  ⟨830, 516, 6, 8, 84⟩,
  ⟨830, 520, 6, 8, 84⟩,
  ⟨830, 522, 6, 8, 106⟩,
  ⟨830, 528, 6, 6, 84⟩,
  ⟨830, 530, 6, 8, 106⟩,
  ⟨830, 532, 6, 8, 106⟩,
  ⟨830, 544, 6, 8, 84⟩,
  ⟨830, 546, 6, 8, 106⟩,
  ⟨830, 548, 4, 10, 106⟩,
  ⟨830, 552, 4, 10, 106⟩,
  ⟨830, 554, 4, 10, 116⟩,
  ⟨830, 560, 6, 8, 106⟩,
  ⟨830, 562, 5, 10, 120⟩,
  ⟨830, 564, 4, 10, 116⟩,
  ⟨830, 768, 6, 8, 84⟩,
  ⟨830, 770, 6, 8, 106⟩,
  ⟨830, 772, 4, 10, 106⟩,
  ⟨830, 776, 4, 10, 106⟩,
  ⟨830, 778, 4, 10, 116⟩,
  ⟨830, 784, 6, 8, 106⟩,
  ⟨830, 786, 5, 10, 120⟩,
  ⟨830, 788, 4, 10, 116⟩,
  ⟨830, 800, 4, 10, 104⟩,
  ⟨830, 802, 4, 10, 114⟩,
  ⟨830, 804, 4, 12, 110⟩,
  ⟨830, 808, 4, 12, 110⟩,
  ⟨830, 810, 4, 12, 112⟩,
  ⟨830, 816, 4, 10, 114⟩,
  ⟨830, 818, 4, 12, 120⟩,
  ⟨830, 820, 4, 12, 112⟩]

theorem erdos1011PriceS10A6L5StarRange830Keys : erdos1011PriceS10A6L5StarRange830Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange830Domain 830 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange830Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange830Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange830 {R J : Nat}
    (hR : 830 ≤ R ∧ R < 831) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange830Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange830Keys erdos1011PriceS10A6L5StarRange830Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange830
