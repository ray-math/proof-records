import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range575Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range575Table : List Erdos1011PriceWitness := [
  ⟨575, 1, 4, 4, 38⟩,
  ⟨575, 2, 4, 4, 38⟩,
  ⟨575, 4, 4, 4, 38⟩,
  ⟨575, 5, 4, 6, 60⟩,
  ⟨575, 8, 4, 4, 38⟩,
  ⟨575, 9, 4, 6, 60⟩,
  ⟨575, 10, 4, 6, 60⟩,
  ⟨575, 16, 4, 4, 38⟩,
  ⟨575, 17, 4, 6, 60⟩,
  ⟨575, 18, 4, 6, 60⟩,
  ⟨575, 20, 4, 6, 60⟩,
  ⟨575, 21, 4, 6, 78⟩,
  ⟨575, 32, 4, 4, 38⟩,
  ⟨575, 33, 4, 4, 60⟩,
  ⟨575, 34, 4, 6, 60⟩,
  ⟨575, 36, 4, 6, 60⟩,
  ⟨575, 37, 4, 6, 76⟩,
  ⟨575, 40, 4, 6, 60⟩,
  ⟨575, 41, 4, 6, 76⟩,
  ⟨575, 42, 4, 6, 78⟩,
  ⟨575, 512, 4, 4, 38⟩,
  ⟨575, 513, 4, 6, 60⟩,
  ⟨575, 514, 4, 6, 60⟩,
  ⟨575, 516, 4, 6, 60⟩,
  ⟨575, 517, 4, 6, 78⟩,
  ⟨575, 520, 4, 6, 60⟩,
  ⟨575, 521, 4, 6, 78⟩,
  ⟨575, 522, 4, 8, 78⟩,
  ⟨575, 528, 4, 6, 60⟩,
  ⟨575, 529, 4, 6, 78⟩,
  ⟨575, 530, 3, 8, 78⟩,
  ⟨575, 532, 4, 8, 78⟩,
  ⟨575, 533, 3, 8, 90⟩,
  ⟨575, 544, 4, 6, 60⟩,
  ⟨575, 545, 4, 6, 76⟩,
  ⟨575, 546, 4, 6, 78⟩,
  ⟨575, 548, 4, 6, 78⟩,
  ⟨575, 549, 4, 8, 88⟩,
  ⟨575, 552, 4, 6, 78⟩,
  ⟨575, 553, 4, 8, 88⟩,
  ⟨575, 554, 3, 8, 90⟩,
  ⟨576, 64, 10, 8, 18⟩,
  ⟨576, 512, 8, 10, 18⟩,
  ⟨576, 576, 0, 10, 20⟩,
  ⟨577, 1, 8, 8, 28⟩,
  ⟨577, 64, 8, 8, 28⟩,
  ⟨577, 65, 8, 8, 36⟩,
  ⟨577, 512, 8, 10, 26⟩,
  ⟨577, 513, 8, 10, 36⟩,
  ⟨577, 576, 8, 10, 36⟩,
  ⟨577, 577, 0, 10, 30⟩,
  ⟨578, 2, 10, 8, 28⟩,
  ⟨578, 64, 10, 8, 28⟩,
  ⟨578, 66, 10, 8, 36⟩,
  ⟨578, 512, 8, 10, 26⟩,
  ⟨578, 514, 6, 10, 36⟩,
  ⟨578, 576, 6, 10, 36⟩,
  ⟨578, 578, 0, 10, 30⟩,
  ⟨579, 1, 8, 8, 32⟩,
  ⟨579, 2, 8, 8, 32⟩,
  ⟨579, 64, 8, 6, 32⟩,
  ⟨579, 65, 8, 8, 48⟩,
  ⟨579, 66, 8, 8, 48⟩,
  ⟨579, 512, 8, 8, 32⟩,
  ⟨579, 513, 6, 10, 50⟩,
  ⟨579, 514, 6, 8, 52⟩,
  ⟨579, 576, 8, 8, 50⟩,
  ⟨579, 577, 6, 10, 52⟩,
  ⟨579, 578, 6, 10, 54⟩,
  ⟨580, 4, 10, 8, 28⟩,
  ⟨580, 64, 10, 8, 28⟩,
  ⟨580, 68, 10, 8, 36⟩,
  ⟨580, 512, 8, 10, 26⟩,
  ⟨580, 516, 6, 10, 36⟩,
  ⟨580, 576, 6, 10, 36⟩,
  ⟨580, 580, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L9Range575Keys : erdos1011PriceS10A5L9Range575Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range575Domain 575 6 := by decide +kernel

theorem erdos1011PriceS10A5L9Range575Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range575Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range575 {R J : Nat}
    (hR : 575 ≤ R ∧ R < 581) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range575Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range575Keys erdos1011PriceS10A5L9Range575Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range575
