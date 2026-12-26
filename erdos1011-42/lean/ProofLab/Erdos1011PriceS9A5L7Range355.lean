import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range355Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range355Table : List Erdos1011PriceWitness := [
  ⟨355, 1, 6, 6, 36⟩,
  ⟨355, 2, 6, 6, 36⟩,
  ⟨355, 32, 6, 6, 36⟩,
  ⟨355, 33, 6, 8, 56⟩,
  ⟨355, 34, 6, 6, 56⟩,
  ⟨355, 64, 6, 6, 36⟩,
  ⟨355, 66, 6, 8, 56⟩,
  ⟨355, 256, 6, 6, 36⟩,
  ⟨355, 257, 6, 8, 56⟩,
  ⟨355, 258, 6, 8, 56⟩,
  ⟨355, 288, 6, 8, 56⟩,
  ⟨355, 289, 6, 8, 68⟩,
  ⟨355, 290, 6, 8, 66⟩,
  ⟨355, 320, 6, 8, 56⟩,
  ⟨355, 322, 6, 8, 68⟩,
  ⟨356, 4, 8, 6, 32⟩,
  ⟨356, 32, 8, 8, 32⟩,
  ⟨356, 36, 8, 8, 48⟩,
  ⟨356, 64, 8, 8, 32⟩,
  ⟨356, 68, 8, 8, 48⟩,
  ⟨356, 256, 8, 8, 32⟩,
  ⟨356, 260, 6, 8, 50⟩,
  ⟨356, 288, 6, 8, 50⟩,
  ⟨356, 292, 6, 10, 52⟩,
  ⟨356, 320, 6, 8, 50⟩,
  ⟨356, 324, 6, 10, 52⟩,
  ⟨357, 1, 8, 6, 38⟩,
  ⟨357, 4, 8, 4, 38⟩,
  ⟨357, 5, 6, 6, 60⟩,
  ⟨357, 32, 6, 6, 40⟩,
  ⟨357, 33, 6, 6, 60⟩,
  ⟨357, 36, 6, 6, 58⟩,
  ⟨357, 37, 6, 8, 68⟩,
  ⟨357, 64, 6, 8, 38⟩,
  ⟨357, 68, 6, 8, 58⟩,
  ⟨357, 256, 6, 8, 38⟩,
  ⟨357, 257, 6, 8, 58⟩,
  ⟨357, 260, 6, 8, 58⟩,
  ⟨357, 261, 6, 8, 68⟩,
  ⟨357, 288, 6, 8, 58⟩,
  ⟨357, 289, 6, 8, 68⟩,
  ⟨357, 292, 6, 8, 66⟩,
  ⟨357, 293, 6, 8, 68⟩,
  ⟨357, 320, 6, 8, 58⟩,
  ⟨357, 324, 4, 8, 68⟩,
  ⟨358, 2, 6, 6, 38⟩,
  ⟨358, 4, 6, 6, 38⟩,
  ⟨358, 32, 6, 6, 38⟩,
  ⟨358, 34, 6, 6, 58⟩,
  ⟨358, 36, 6, 8, 56⟩,
  ⟨358, 64, 6, 6, 38⟩,
  ⟨358, 66, 6, 6, 60⟩,
  ⟨358, 68, 6, 6, 58⟩,
  ⟨358, 256, 6, 8, 36⟩,
  ⟨358, 258, 6, 8, 56⟩,
  ⟨358, 260, 6, 8, 56⟩,
  ⟨358, 288, 6, 8, 56⟩,
  ⟨358, 290, 4, 8, 66⟩,
  ⟨358, 292, 4, 8, 62⟩,
  ⟨358, 320, 6, 8, 56⟩,
  ⟨358, 322, 6, 8, 68⟩,
  ⟨358, 324, 4, 8, 66⟩]

theorem erdos1011PriceS9A5L7Range355Keys : erdos1011PriceS9A5L7Range355Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range355Domain 355 4 := by decide +kernel

theorem erdos1011PriceS9A5L7Range355Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range355Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range355 {R J : Nat}
    (hR : 355 ≤ R ∧ R < 359) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range355Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range355Keys erdos1011PriceS9A5L7Range355Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range355
