import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range815Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range815Table : List Erdos1011PriceWitness := [
  ⟨815, 1, 6, 4, 52⟩,
  ⟨815, 2, 6, 6, 52⟩,
  ⟨815, 4, 6, 6, 52⟩,
  ⟨815, 5, 6, 6, 84⟩,
  ⟨815, 8, 6, 4, 52⟩,
  ⟨815, 9, 6, 6, 84⟩,
  ⟨815, 10, 6, 6, 84⟩,
  ⟨815, 32, 6, 6, 52⟩,
  ⟨815, 33, 6, 6, 84⟩,
  ⟨815, 34, 6, 8, 84⟩,
  ⟨815, 36, 6, 8, 84⟩,
  ⟨815, 37, 6, 8, 106⟩,
  ⟨815, 40, 6, 6, 84⟩,
  ⟨815, 41, 6, 8, 106⟩,
  ⟨815, 42, 6, 8, 106⟩,
  ⟨815, 256, 6, 6, 52⟩,
  ⟨815, 257, 6, 6, 84⟩,
  ⟨815, 258, 6, 8, 84⟩,
  ⟨815, 260, 6, 8, 84⟩,
  ⟨815, 261, 6, 8, 106⟩,
  ⟨815, 264, 6, 6, 84⟩,
  ⟨815, 265, 6, 8, 106⟩,
  ⟨815, 266, 6, 8, 106⟩,
  ⟨815, 288, 6, 8, 84⟩,
  ⟨815, 289, 6, 8, 106⟩,
  ⟨815, 290, 4, 10, 104⟩,
  ⟨815, 292, 4, 10, 104⟩,
  ⟨815, 293, 4, 10, 112⟩,
  ⟨815, 296, 6, 8, 106⟩,
  ⟨815, 297, 5, 10, 118⟩,
  ⟨815, 298, 4, 10, 112⟩,
  ⟨815, 512, 6, 6, 52⟩,
  ⟨815, 513, 6, 6, 84⟩,
  ⟨815, 514, 6, 8, 84⟩,
  ⟨815, 516, 6, 8, 84⟩,
  ⟨815, 517, 6, 8, 106⟩,
  ⟨815, 520, 6, 6, 84⟩,
  ⟨815, 521, 6, 8, 106⟩,
  ⟨815, 522, 6, 8, 106⟩,
  ⟨815, 544, 6, 8, 84⟩,
  ⟨815, 545, 6, 8, 106⟩,
  ⟨815, 546, 4, 10, 104⟩,
  ⟨815, 548, 4, 10, 104⟩,
  ⟨815, 549, 4, 10, 112⟩,
  ⟨815, 552, 6, 8, 106⟩,
  ⟨815, 553, 5, 10, 118⟩,
  ⟨815, 554, 4, 10, 112⟩,
  ⟨815, 768, 6, 8, 84⟩,
  ⟨815, 769, 6, 8, 106⟩,
  ⟨815, 770, 4, 10, 104⟩,
  ⟨815, 772, 4, 10, 104⟩,
  ⟨815, 773, 4, 10, 112⟩,
  ⟨815, 776, 6, 8, 106⟩,
  ⟨815, 777, 5, 10, 118⟩,
  ⟨815, 778, 4, 10, 112⟩,
  ⟨815, 800, 4, 10, 102⟩,
  ⟨815, 801, 4, 10, 110⟩,
  ⟨815, 802, 4, 10, 102⟩,
  ⟨815, 804, 4, 10, 102⟩,
  ⟨815, 805, 4, 10, 102⟩,
  ⟨815, 808, 4, 10, 110⟩,
  ⟨815, 809, 4, 10, 110⟩,
  ⟨815, 810, 4, 10, 102⟩,
  ⟨816, 16, 10, 8, 38⟩,
  ⟨816, 32, 10, 10, 40⟩,
  ⟨816, 48, 10, 10, 60⟩,
  ⟨816, 256, 10, 10, 40⟩,
  ⟨816, 272, 10, 10, 60⟩,
  ⟨816, 288, 8, 10, 58⟩,
  ⟨816, 304, 8, 10, 60⟩,
  ⟨816, 512, 10, 10, 40⟩,
  ⟨816, 528, 10, 10, 60⟩,
  ⟨816, 544, 8, 10, 58⟩,
  ⟨816, 560, 8, 10, 60⟩,
  ⟨816, 768, 8, 10, 58⟩,
  ⟨816, 784, 8, 10, 60⟩,
  ⟨816, 800, 6, 10, 52⟩,
  ⟨816, 816, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range815Keys : erdos1011PriceS10A5L5Range815Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range815Domain 815 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range815Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range815Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range815 {R J : Nat}
    (hR : 815 ≤ R ∧ R < 817) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range815Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range815Keys erdos1011PriceS10A5L5Range815Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range815
