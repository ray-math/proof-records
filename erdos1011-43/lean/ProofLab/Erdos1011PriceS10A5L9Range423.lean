import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range423Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range423Table : List Erdos1011PriceWitness := [
  ⟨423, 1, 6, 8, 48⟩,
  ⟨423, 2, 6, 8, 48⟩,
  ⟨423, 4, 8, 6, 48⟩,
  ⟨423, 5, 6, 8, 74⟩,
  ⟨423, 32, 8, 4, 46⟩,
  ⟨423, 33, 6, 8, 74⟩,
  ⟨423, 34, 6, 8, 74⟩,
  ⟨423, 36, 6, 6, 74⟩,
  ⟨423, 37, 6, 8, 88⟩,
  ⟨423, 128, 8, 6, 46⟩,
  ⟨423, 129, 6, 8, 74⟩,
  ⟨423, 130, 6, 8, 74⟩,
  ⟨423, 132, 6, 6, 76⟩,
  ⟨423, 133, 6, 8, 90⟩,
  ⟨423, 160, 6, 6, 76⟩,
  ⟨423, 161, 6, 8, 90⟩,
  ⟨423, 162, 6, 8, 90⟩,
  ⟨423, 164, 6, 8, 90⟩,
  ⟨423, 165, 6, 8, 96⟩,
  ⟨423, 256, 6, 8, 48⟩,
  ⟨423, 258, 6, 8, 74⟩,
  ⟨423, 260, 6, 8, 74⟩,
  ⟨423, 288, 6, 8, 74⟩,
  ⟨423, 290, 6, 8, 90⟩,
  ⟨423, 292, 6, 8, 88⟩,
  ⟨424, 8, 8, 8, 38⟩,
  ⟨424, 32, 8, 6, 38⟩,
  ⟨424, 40, 8, 8, 54⟩,
  ⟨424, 128, 8, 8, 38⟩,
  ⟨424, 136, 8, 8, 54⟩,
  ⟨424, 160, 8, 8, 56⟩,
  ⟨424, 168, 8, 10, 58⟩,
  ⟨424, 256, 8, 10, 36⟩,
  ⟨424, 264, 8, 10, 54⟩,
  ⟨424, 288, 8, 8, 54⟩,
  ⟨424, 296, 8, 10, 56⟩,
  ⟨425, 1, 8, 8, 46⟩,
  ⟨425, 8, 8, 6, 46⟩,
  ⟨425, 9, 8, 8, 70⟩,
  ⟨425, 32, 8, 6, 44⟩,
  ⟨425, 33, 8, 8, 70⟩,
  ⟨425, 40, 8, 6, 70⟩,
  ⟨425, 41, 8, 8, 78⟩,
  ⟨425, 128, 8, 8, 46⟩,
  ⟨425, 129, 8, 8, 72⟩,
  ⟨425, 136, 8, 8, 70⟩,
  ⟨425, 137, 8, 8, 80⟩,
  ⟨425, 160, 8, 8, 70⟩,
  ⟨425, 161, 8, 8, 82⟩,
  ⟨425, 168, 8, 8, 80⟩,
  ⟨425, 169, 8, 10, 76⟩,
  ⟨425, 256, 8, 10, 44⟩,
  ⟨425, 264, 8, 10, 70⟩,
  ⟨425, 288, 8, 8, 70⟩,
  ⟨425, 296, 8, 10, 80⟩,
  ⟨426, 2, 8, 6, 44⟩,
  ⟨426, 8, 8, 6, 44⟩,
  ⟨426, 10, 8, 8, 68⟩,
  ⟨426, 32, 8, 6, 44⟩,
  ⟨426, 34, 8, 6, 68⟩,
  ⟨426, 40, 8, 8, 68⟩,
  ⟨426, 42, 8, 8, 76⟩,
  ⟨426, 128, 8, 8, 44⟩,
  ⟨426, 130, 8, 8, 68⟩,
  ⟨426, 136, 8, 8, 68⟩,
  ⟨426, 138, 6, 8, 76⟩,
  ⟨426, 160, 8, 8, 70⟩,
  ⟨426, 162, 6, 8, 78⟩,
  ⟨426, 168, 6, 8, 80⟩,
  ⟨426, 170, 8, 8, 74⟩,
  ⟨426, 256, 8, 8, 44⟩,
  ⟨426, 258, 8, 8, 70⟩,
  ⟨426, 264, 8, 8, 68⟩,
  ⟨426, 266, 6, 8, 80⟩,
  ⟨426, 288, 8, 8, 68⟩,
  ⟨426, 290, 6, 8, 78⟩,
  ⟨426, 296, 6, 8, 76⟩,
  ⟨426, 298, 8, 8, 74⟩]

theorem erdos1011PriceS10A5L9Range423Keys : erdos1011PriceS10A5L9Range423Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range423Domain 423 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range423Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range423Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range423 {R J : Nat}
    (hR : 423 ≤ R ∧ R < 427) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range423Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range423Keys erdos1011PriceS10A5L9Range423Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range423
