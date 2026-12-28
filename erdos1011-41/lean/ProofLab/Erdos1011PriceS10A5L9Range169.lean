import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range169Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range169Table : List Erdos1011PriceWitness := [
  ⟨169, 1, 8, 8, 36⟩,
  ⟨169, 8, 8, 8, 36⟩,
  ⟨169, 9, 6, 8, 52⟩,
  ⟨169, 32, 8, 8, 36⟩,
  ⟨169, 33, 8, 8, 52⟩,
  ⟨169, 40, 8, 8, 54⟩,
  ⟨169, 41, 6, 8, 52⟩,
  ⟨169, 128, 8, 8, 36⟩,
  ⟨169, 129, 8, 8, 54⟩,
  ⟨169, 136, 8, 8, 52⟩,
  ⟨169, 137, 6, 8, 52⟩,
  ⟨169, 160, 8, 8, 52⟩,
  ⟨169, 161, 8, 8, 56⟩,
  ⟨169, 168, 8, 8, 56⟩,
  ⟨169, 169, 0, 10, 40⟩,
  ⟨170, 2, 8, 8, 36⟩,
  ⟨170, 8, 8, 8, 36⟩,
  ⟨170, 10, 8, 8, 54⟩,
  ⟨170, 32, 8, 8, 36⟩,
  ⟨170, 34, 8, 8, 52⟩,
  ⟨170, 40, 8, 8, 52⟩,
  ⟨170, 42, 8, 8, 56⟩,
  ⟨170, 128, 8, 8, 36⟩,
  ⟨170, 130, 6, 8, 52⟩,
  ⟨170, 136, 8, 8, 52⟩,
  ⟨170, 138, 6, 8, 52⟩,
  ⟨170, 160, 8, 8, 54⟩,
  ⟨170, 162, 6, 8, 52⟩,
  ⟨170, 168, 8, 8, 56⟩,
  ⟨170, 170, 0, 10, 40⟩,
  ⟨171, 1, 8, 8, 44⟩,
  ⟨171, 2, 8, 8, 44⟩,
  ⟨171, 8, 8, 6, 44⟩,
  ⟨171, 9, 8, 8, 68⟩,
  ⟨171, 10, 8, 8, 70⟩,
  ⟨171, 32, 8, 6, 44⟩,
  ⟨171, 33, 8, 8, 68⟩,
  ⟨171, 34, 8, 8, 68⟩,
  ⟨171, 40, 8, 8, 68⟩,
  ⟨171, 41, 6, 8, 76⟩,
  ⟨171, 42, 6, 8, 80⟩,
  ⟨171, 128, 8, 6, 44⟩,
  ⟨171, 129, 8, 8, 70⟩,
  ⟨171, 130, 8, 8, 68⟩,
  ⟨171, 136, 8, 6, 68⟩,
  ⟨171, 137, 6, 8, 78⟩,
  ⟨171, 138, 6, 8, 78⟩,
  ⟨171, 160, 8, 8, 68⟩,
  ⟨171, 161, 6, 8, 80⟩,
  ⟨171, 162, 6, 8, 76⟩,
  ⟨171, 168, 8, 8, 76⟩,
  ⟨171, 169, 8, 8, 74⟩,
  ⟨171, 170, 8, 8, 74⟩,
  ⟨172, 4, 8, 10, 36⟩,
  ⟨172, 8, 8, 8, 38⟩,
  ⟨172, 32, 8, 6, 38⟩,
  ⟨172, 36, 8, 8, 54⟩,
  ⟨172, 40, 8, 8, 56⟩,
  ⟨172, 128, 8, 8, 38⟩,
  ⟨172, 132, 8, 10, 54⟩,
  ⟨172, 136, 8, 8, 54⟩,
  ⟨172, 160, 8, 8, 54⟩,
  ⟨172, 164, 8, 10, 56⟩,
  ⟨172, 168, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L9Range169Keys : erdos1011PriceS10A5L9Range169Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range169Domain 169 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range169Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range169Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range169 {R J : Nat}
    (hR : 169 ≤ R ∧ R < 173) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range169Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range169Keys erdos1011PriceS10A5L9Range169Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range169
