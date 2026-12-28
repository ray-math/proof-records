import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange827Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange827Table : List Erdos1011PriceWitness := [
  ⟨827, 1, 6, 6, 52⟩,
  ⟨827, 2, 6, 4, 52⟩,
  ⟨827, 8, 6, 4, 52⟩,
  ⟨827, 9, 6, 6, 84⟩,
  ⟨827, 10, 6, 6, 84⟩,
  ⟨827, 16, 6, 6, 52⟩,
  ⟨827, 18, 6, 6, 84⟩,
  ⟨827, 32, 6, 6, 52⟩,
  ⟨827, 33, 6, 8, 84⟩,
  ⟨827, 34, 6, 6, 84⟩,
  ⟨827, 40, 6, 6, 84⟩,
  ⟨827, 41, 6, 8, 106⟩,
  ⟨827, 42, 6, 8, 106⟩,
  ⟨827, 48, 6, 8, 84⟩,
  ⟨827, 50, 6, 8, 106⟩,
  ⟨827, 256, 6, 6, 52⟩,
  ⟨827, 257, 6, 8, 84⟩,
  ⟨827, 258, 6, 6, 84⟩,
  ⟨827, 264, 6, 6, 84⟩,
  ⟨827, 265, 6, 8, 106⟩,
  ⟨827, 266, 6, 8, 106⟩,
  ⟨827, 272, 6, 8, 84⟩,
  ⟨827, 274, 6, 8, 106⟩,
  ⟨827, 288, 6, 8, 84⟩,
  ⟨827, 289, 4, 10, 106⟩,
  ⟨827, 290, 6, 8, 106⟩,
  ⟨827, 296, 6, 8, 106⟩,
  ⟨827, 297, 4, 10, 116⟩,
  ⟨827, 298, 5, 10, 120⟩,
  ⟨827, 304, 4, 10, 106⟩,
  ⟨827, 306, 4, 10, 116⟩,
  ⟨827, 512, 6, 6, 52⟩,
  ⟨827, 513, 6, 8, 84⟩,
  ⟨827, 514, 6, 6, 84⟩,
  ⟨827, 520, 6, 6, 84⟩,
  ⟨827, 521, 6, 8, 106⟩,
  ⟨827, 522, 6, 8, 106⟩,
  ⟨827, 528, 6, 8, 84⟩,
  ⟨827, 530, 6, 8, 106⟩,
  ⟨827, 544, 6, 8, 84⟩,
  ⟨827, 545, 4, 10, 106⟩,
  ⟨827, 546, 6, 8, 106⟩,
  ⟨827, 552, 6, 8, 106⟩,
  ⟨827, 553, 4, 10, 116⟩,
  ⟨827, 554, 5, 10, 120⟩,
  ⟨827, 560, 4, 10, 106⟩,
  ⟨827, 562, 4, 10, 116⟩,
  ⟨827, 768, 6, 8, 84⟩,
  ⟨827, 769, 4, 10, 106⟩,
  ⟨827, 770, 6, 8, 106⟩,
  ⟨827, 776, 6, 8, 106⟩,
  ⟨827, 777, 4, 10, 116⟩,
  ⟨827, 778, 5, 10, 120⟩,
  ⟨827, 784, 4, 10, 106⟩,
  ⟨827, 786, 4, 10, 116⟩,
  ⟨827, 800, 4, 10, 104⟩,
  ⟨827, 801, 4, 12, 110⟩,
  ⟨827, 802, 4, 10, 114⟩,
  ⟨827, 808, 4, 10, 114⟩,
  ⟨827, 809, 4, 12, 112⟩,
  ⟨827, 810, 4, 12, 120⟩,
  ⟨827, 816, 4, 12, 110⟩,
  ⟨827, 818, 4, 12, 112⟩]

theorem erdos1011PriceS10A6L5StarRange827Keys : erdos1011PriceS10A6L5StarRange827Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange827Domain 827 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange827Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange827Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange827 {R J : Nat}
    (hR : 827 ≤ R ∧ R < 828) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange827Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange827Keys erdos1011PriceS10A6L5StarRange827Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange827
