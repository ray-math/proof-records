import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange823Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange823Table : List Erdos1011PriceWitness := [
  ⟨823, 1, 6, 6, 52⟩,
  ⟨823, 2, 6, 6, 52⟩,
  ⟨823, 4, 6, 4, 52⟩,
  ⟨823, 5, 6, 6, 84⟩,
  ⟨823, 16, 6, 4, 52⟩,
  ⟨823, 18, 6, 6, 84⟩,
  ⟨823, 20, 6, 6, 84⟩,
  ⟨823, 32, 6, 6, 52⟩,
  ⟨823, 33, 6, 8, 84⟩,
  ⟨823, 34, 6, 8, 84⟩,
  ⟨823, 36, 6, 6, 84⟩,
  ⟨823, 37, 6, 8, 106⟩,
  ⟨823, 48, 6, 6, 84⟩,
  ⟨823, 50, 6, 8, 106⟩,
  ⟨823, 52, 6, 8, 106⟩,
  ⟨823, 256, 6, 6, 52⟩,
  ⟨823, 257, 6, 8, 84⟩,
  ⟨823, 258, 6, 8, 84⟩,
  ⟨823, 260, 6, 6, 84⟩,
  ⟨823, 261, 6, 8, 106⟩,
  ⟨823, 272, 6, 6, 84⟩,
  ⟨823, 274, 6, 8, 106⟩,
  ⟨823, 276, 6, 8, 106⟩,
  ⟨823, 288, 6, 8, 84⟩,
  ⟨823, 289, 4, 10, 106⟩,
  ⟨823, 290, 4, 10, 106⟩,
  ⟨823, 292, 6, 8, 106⟩,
  ⟨823, 293, 4, 10, 116⟩,
  ⟨823, 304, 6, 8, 106⟩,
  ⟨823, 306, 4, 10, 116⟩,
  ⟨823, 308, 5, 10, 120⟩,
  ⟨823, 512, 6, 6, 52⟩,
  ⟨823, 513, 6, 8, 84⟩,
  ⟨823, 514, 6, 8, 84⟩,
  ⟨823, 516, 6, 6, 84⟩,
  ⟨823, 517, 6, 8, 106⟩,
  ⟨823, 528, 6, 6, 84⟩,
  ⟨823, 530, 6, 8, 106⟩,
  ⟨823, 532, 6, 8, 106⟩,
  ⟨823, 544, 6, 8, 84⟩,
  ⟨823, 545, 4, 10, 106⟩,
  ⟨823, 546, 4, 10, 106⟩,
  ⟨823, 548, 6, 8, 106⟩,
  ⟨823, 549, 4, 10, 116⟩,
  ⟨823, 560, 6, 8, 106⟩,
  ⟨823, 562, 4, 10, 116⟩,
  ⟨823, 564, 5, 10, 120⟩,
  ⟨823, 768, 6, 8, 84⟩,
  ⟨823, 769, 4, 10, 106⟩,
  ⟨823, 770, 4, 10, 106⟩,
  ⟨823, 772, 6, 8, 106⟩,
  ⟨823, 773, 4, 10, 116⟩,
  ⟨823, 784, 6, 8, 106⟩,
  ⟨823, 786, 4, 10, 116⟩,
  ⟨823, 788, 5, 10, 120⟩,
  ⟨823, 800, 4, 10, 104⟩,
  ⟨823, 801, 4, 12, 110⟩,
  ⟨823, 802, 4, 12, 110⟩,
  ⟨823, 804, 4, 10, 114⟩,
  ⟨823, 805, 4, 12, 112⟩,
  ⟨823, 816, 4, 10, 114⟩,
  ⟨823, 818, 4, 12, 112⟩,
  ⟨823, 820, 4, 12, 120⟩]

theorem erdos1011PriceS10A6L5StarRange823Keys : erdos1011PriceS10A6L5StarRange823Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange823Domain 823 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange823Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange823Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange823 {R J : Nat}
    (hR : 823 ≤ R ∧ R < 824) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange823Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange823Keys erdos1011PriceS10A6L5StarRange823Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange823
