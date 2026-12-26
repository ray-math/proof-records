import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range251Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range251Table : List Erdos1011PriceWitness := [
  ⟨251, 1, 4, 4, 38⟩,
  ⟨251, 2, 4, 2, 38⟩,
  ⟨251, 8, 4, 2, 38⟩,
  ⟨251, 9, 4, 4, 60⟩,
  ⟨251, 10, 4, 4, 60⟩,
  ⟨251, 16, 4, 4, 38⟩,
  ⟨251, 17, 4, 6, 60⟩,
  ⟨251, 18, 4, 4, 60⟩,
  ⟨251, 32, 4, 4, 38⟩,
  ⟨251, 33, 4, 6, 60⟩,
  ⟨251, 34, 4, 4, 60⟩,
  ⟨251, 40, 4, 4, 60⟩,
  ⟨251, 41, 4, 6, 76⟩,
  ⟨251, 42, 4, 6, 76⟩,
  ⟨251, 64, 4, 4, 38⟩,
  ⟨251, 66, 4, 4, 60⟩,
  ⟨251, 72, 4, 4, 60⟩,
  ⟨251, 74, 4, 6, 76⟩,
  ⟨251, 80, 4, 6, 60⟩,
  ⟨251, 82, 4, 6, 76⟩,
  ⟨251, 128, 4, 4, 38⟩,
  ⟨251, 129, 4, 6, 60⟩,
  ⟨251, 130, 4, 4, 60⟩,
  ⟨251, 136, 4, 4, 60⟩,
  ⟨251, 137, 4, 6, 76⟩,
  ⟨251, 138, 4, 6, 76⟩,
  ⟨251, 144, 4, 6, 60⟩,
  ⟨251, 145, 3, 8, 74⟩,
  ⟨251, 146, 4, 6, 76⟩,
  ⟨251, 160, 4, 6, 60⟩,
  ⟨251, 161, 3, 8, 76⟩,
  ⟨251, 162, 4, 6, 76⟩,
  ⟨251, 168, 4, 6, 76⟩,
  ⟨251, 169, 3, 8, 85⟩,
  ⟨251, 170, 4, 8, 88⟩,
  ⟨251, 192, 4, 6, 60⟩,
  ⟨251, 194, 4, 6, 76⟩,
  ⟨251, 200, 4, 6, 76⟩,
  ⟨251, 202, 4, 8, 88⟩,
  ⟨251, 208, 3, 8, 76⟩,
  ⟨251, 210, 3, 8, 85⟩,
  ⟨252, 4, 6, 4, 36⟩,
  ⟨252, 8, 6, 6, 36⟩,
  ⟨252, 16, 6, 6, 36⟩,
  ⟨252, 20, 4, 6, 60⟩,
  ⟨252, 32, 6, 6, 36⟩,
  ⟨252, 36, 4, 6, 60⟩,
  ⟨252, 40, 4, 6, 60⟩,
  ⟨252, 64, 6, 4, 36⟩,
  ⟨252, 68, 4, 6, 60⟩,
  ⟨252, 72, 4, 6, 60⟩,
  ⟨252, 80, 4, 6, 60⟩,
  ⟨252, 84, 4, 6, 72⟩,
  ⟨252, 128, 6, 6, 36⟩,
  ⟨252, 132, 4, 6, 60⟩,
  ⟨252, 136, 4, 6, 60⟩,
  ⟨252, 144, 4, 6, 60⟩,
  ⟨252, 148, 4, 8, 72⟩,
  ⟨252, 160, 4, 6, 60⟩,
  ⟨252, 164, 4, 8, 72⟩,
  ⟨252, 168, 4, 8, 72⟩,
  ⟨252, 192, 4, 6, 60⟩,
  ⟨252, 196, 4, 6, 72⟩,
  ⟨252, 200, 4, 8, 72⟩,
  ⟨252, 208, 4, 8, 72⟩,
  ⟨252, 212, 4, 8, 78⟩]

theorem erdos1011PriceS9A5L7Range251Keys : erdos1011PriceS9A5L7Range251Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range251Domain 251 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range251Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range251Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range251 {R J : Nat}
    (hR : 251 ≤ R ∧ R < 253) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range251Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range251Keys erdos1011PriceS9A5L7Range251Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range251
