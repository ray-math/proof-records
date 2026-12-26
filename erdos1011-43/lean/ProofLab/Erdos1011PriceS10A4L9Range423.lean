import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range423Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range423Table : List Erdos1011PriceWitness := [
  ⟨423, 1, 6, 8, 48⟩,
  ⟨423, 2, 6, 8, 48⟩,
  ⟨423, 4, 8, 6, 48⟩,
  ⟨423, 5, 6, 8, 72⟩,
  ⟨423, 32, 8, 4, 46⟩,
  ⟨423, 33, 6, 8, 74⟩,
  ⟨423, 34, 6, 8, 74⟩,
  ⟨423, 36, 6, 6, 74⟩,
  ⟨423, 37, 6, 8, 86⟩,
  ⟨423, 128, 8, 6, 46⟩,
  ⟨423, 129, 6, 8, 74⟩,
  ⟨423, 130, 6, 8, 74⟩,
  ⟨423, 132, 6, 6, 76⟩,
  ⟨423, 133, 6, 8, 86⟩,
  ⟨423, 160, 6, 6, 76⟩,
  ⟨423, 161, 6, 8, 88⟩,
  ⟨423, 162, 6, 8, 88⟩,
  ⟨423, 164, 6, 8, 90⟩,
  ⟨423, 165, 6, 8, 88⟩,
  ⟨423, 256, 6, 8, 48⟩,
  ⟨423, 258, 6, 8, 70⟩,
  ⟨423, 260, 6, 8, 72⟩,
  ⟨423, 288, 6, 8, 74⟩,
  ⟨423, 290, 6, 8, 84⟩,
  ⟨423, 292, 6, 8, 86⟩,
  ⟨424, 8, 8, 8, 32⟩,
  ⟨424, 32, 8, 6, 32⟩,
  ⟨424, 40, 8, 8, 48⟩,
  ⟨424, 128, 8, 8, 32⟩,
  ⟨424, 136, 8, 8, 48⟩,
  ⟨424, 160, 8, 8, 48⟩,
  ⟨424, 168, 8, 8, 48⟩,
  ⟨424, 256, 8, 8, 32⟩,
  ⟨424, 264, 8, 8, 48⟩,
  ⟨424, 288, 8, 8, 48⟩,
  ⟨424, 296, 8, 8, 48⟩,
  ⟨425, 1, 8, 8, 40⟩,
  ⟨425, 8, 8, 6, 40⟩,
  ⟨425, 9, 8, 8, 64⟩,
  ⟨425, 32, 8, 6, 38⟩,
  ⟨425, 33, 8, 8, 64⟩,
  ⟨425, 40, 8, 6, 64⟩,
  ⟨425, 41, 8, 8, 72⟩,
  ⟨425, 128, 8, 8, 40⟩,
  ⟨425, 129, 8, 8, 64⟩,
  ⟨425, 136, 8, 8, 64⟩,
  ⟨425, 137, 8, 8, 72⟩,
  ⟨425, 160, 8, 8, 64⟩,
  ⟨425, 161, 8, 8, 72⟩,
  ⟨425, 168, 8, 8, 72⟩,
  ⟨425, 169, 8, 8, 64⟩,
  ⟨425, 256, 8, 8, 40⟩,
  ⟨425, 264, 6, 8, 64⟩,
  ⟨425, 288, 8, 8, 64⟩,
  ⟨425, 296, 6, 8, 72⟩,
  ⟨426, 2, 8, 6, 40⟩,
  ⟨426, 8, 8, 6, 40⟩,
  ⟨426, 10, 8, 8, 64⟩,
  ⟨426, 32, 8, 6, 40⟩,
  ⟨426, 34, 8, 6, 64⟩,
  ⟨426, 40, 8, 8, 64⟩,
  ⟨426, 42, 8, 8, 72⟩,
  ⟨426, 128, 8, 8, 40⟩,
  ⟨426, 130, 6, 8, 64⟩,
  ⟨426, 136, 6, 8, 64⟩,
  ⟨426, 138, 6, 8, 70⟩,
  ⟨426, 160, 6, 8, 64⟩,
  ⟨426, 162, 6, 8, 70⟩,
  ⟨426, 168, 6, 8, 70⟩,
  ⟨426, 170, 6, 8, 64⟩,
  ⟨426, 256, 8, 8, 40⟩,
  ⟨426, 258, 6, 8, 64⟩,
  ⟨426, 264, 6, 8, 64⟩,
  ⟨426, 266, 6, 8, 70⟩,
  ⟨426, 288, 6, 8, 64⟩,
  ⟨426, 290, 6, 8, 70⟩,
  ⟨426, 296, 6, 8, 70⟩,
  ⟨426, 298, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L9Range423Keys : erdos1011PriceS10A4L9Range423Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range423Domain 423 4 := by decide +kernel

theorem erdos1011PriceS10A4L9Range423Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range423Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range423 {R J : Nat}
    (hR : 423 ≤ R ∧ R < 427) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range423Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range423Keys erdos1011PriceS10A4L9Range423Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range423
