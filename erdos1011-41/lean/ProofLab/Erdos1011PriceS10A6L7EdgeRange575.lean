import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange575Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange575Table : List Erdos1011PriceWitness := [
  ⟨575, 1, 6, 4, 52⟩,
  ⟨575, 2, 6, 6, 52⟩,
  ⟨575, 4, 6, 6, 52⟩,
  ⟨575, 5, 6, 6, 84⟩,
  ⟨575, 8, 6, 6, 52⟩,
  ⟨575, 9, 6, 6, 84⟩,
  ⟨575, 10, 6, 8, 84⟩,
  ⟨575, 16, 6, 6, 52⟩,
  ⟨575, 17, 6, 6, 84⟩,
  ⟨575, 18, 6, 8, 84⟩,
  ⟨575, 20, 6, 8, 84⟩,
  ⟨575, 21, 6, 8, 106⟩,
  ⟨575, 32, 6, 4, 52⟩,
  ⟨575, 33, 6, 6, 84⟩,
  ⟨575, 34, 6, 6, 84⟩,
  ⟨575, 36, 6, 6, 84⟩,
  ⟨575, 37, 6, 8, 106⟩,
  ⟨575, 40, 6, 6, 84⟩,
  ⟨575, 41, 6, 8, 106⟩,
  ⟨575, 42, 6, 8, 106⟩,
  ⟨575, 512, 6, 6, 52⟩,
  ⟨575, 513, 6, 6, 84⟩,
  ⟨575, 514, 6, 8, 84⟩,
  ⟨575, 516, 6, 8, 84⟩,
  ⟨575, 517, 6, 8, 106⟩,
  ⟨575, 520, 6, 8, 84⟩,
  ⟨575, 521, 6, 8, 106⟩,
  ⟨575, 522, 4, 10, 106⟩,
  ⟨575, 528, 6, 8, 84⟩,
  ⟨575, 529, 6, 8, 106⟩,
  ⟨575, 530, 4, 10, 104⟩,
  ⟨575, 532, 4, 10, 106⟩,
  ⟨575, 533, 4, 10, 116⟩,
  ⟨575, 544, 6, 6, 84⟩,
  ⟨575, 545, 6, 8, 106⟩,
  ⟨575, 546, 6, 8, 106⟩,
  ⟨575, 548, 6, 8, 106⟩,
  ⟨575, 549, 5, 10, 120⟩,
  ⟨575, 552, 6, 8, 106⟩,
  ⟨575, 553, 5, 10, 120⟩,
  ⟨575, 554, 4, 10, 116⟩,
  ⟨576, 64, 10, 10, 28⟩,
  ⟨576, 512, 10, 12, 22⟩,
  ⟨576, 576, 0, 12, 24⟩,
  ⟨577, 1, 10, 10, 32⟩,
  ⟨577, 64, 10, 10, 32⟩,
  ⟨577, 512, 10, 10, 32⟩,
  ⟨577, 513, 10, 12, 44⟩,
  ⟨577, 576, 10, 12, 44⟩,
  ⟨578, 2, 10, 8, 36⟩,
  ⟨578, 64, 10, 8, 36⟩,
  ⟨578, 66, 10, 10, 46⟩,
  ⟨578, 512, 8, 12, 32⟩,
  ⟨578, 514, 8, 12, 42⟩,
  ⟨578, 576, 8, 12, 42⟩,
  ⟨578, 578, 0, 12, 36⟩,
  ⟨579, 1, 10, 10, 40⟩,
  ⟨579, 2, 10, 8, 40⟩,
  ⟨579, 64, 10, 8, 40⟩,
  ⟨579, 66, 10, 10, 60⟩,
  ⟨579, 512, 10, 10, 40⟩,
  ⟨579, 513, 8, 12, 60⟩,
  ⟨579, 514, 8, 10, 62⟩,
  ⟨579, 576, 8, 10, 62⟩,
  ⟨579, 578, 8, 12, 66⟩,
  ⟨580, 4, 10, 10, 34⟩,
  ⟨580, 64, 10, 10, 34⟩,
  ⟨580, 68, 10, 10, 44⟩,
  ⟨580, 512, 10, 12, 32⟩,
  ⟨580, 516, 8, 12, 44⟩,
  ⟨580, 576, 8, 12, 44⟩,
  ⟨580, 580, 0, 12, 36⟩]

theorem erdos1011PriceS10A6L7EdgeRange575Keys : erdos1011PriceS10A6L7EdgeRange575Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange575Domain 575 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange575Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange575Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange575 {R J : Nat}
    (hR : 575 ≤ R ∧ R < 581) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange575Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange575Keys erdos1011PriceS10A6L7EdgeRange575Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange575
