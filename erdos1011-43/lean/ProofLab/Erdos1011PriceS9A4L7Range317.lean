import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range317Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range317Table : List Erdos1011PriceWitness := [
  ⟨317, 1, 6, 2, 40⟩,
  ⟨317, 4, 6, 4, 42⟩,
  ⟨317, 5, 6, 4, 66⟩,
  ⟨317, 8, 6, 6, 42⟩,
  ⟨317, 9, 6, 6, 66⟩,
  ⟨317, 16, 6, 6, 42⟩,
  ⟨317, 17, 6, 6, 66⟩,
  ⟨317, 20, 6, 6, 68⟩,
  ⟨317, 21, 4, 6, 82⟩,
  ⟨317, 32, 6, 4, 42⟩,
  ⟨317, 33, 6, 4, 66⟩,
  ⟨317, 36, 6, 6, 66⟩,
  ⟨317, 37, 6, 6, 80⟩,
  ⟨317, 40, 6, 6, 68⟩,
  ⟨317, 41, 4, 6, 82⟩,
  ⟨317, 256, 6, 6, 42⟩,
  ⟨317, 257, 6, 6, 66⟩,
  ⟨317, 260, 6, 6, 68⟩,
  ⟨317, 261, 4, 6, 82⟩,
  ⟨317, 264, 4, 8, 62⟩,
  ⟨317, 265, 4, 8, 74⟩,
  ⟨317, 272, 4, 8, 62⟩,
  ⟨317, 273, 4, 8, 74⟩,
  ⟨317, 276, 4, 8, 72⟩,
  ⟨317, 277, 4, 8, 76⟩,
  ⟨317, 288, 6, 6, 68⟩,
  ⟨317, 289, 4, 6, 82⟩,
  ⟨317, 292, 4, 8, 80⟩,
  ⟨317, 293, 4, 8, 84⟩,
  ⟨317, 296, 4, 8, 72⟩,
  ⟨317, 297, 4, 8, 76⟩,
  ⟨318, 2, 6, 4, 36⟩,
  ⟨318, 4, 6, 6, 36⟩,
  ⟨318, 8, 6, 6, 36⟩,
  ⟨318, 10, 4, 6, 60⟩,
  ⟨318, 16, 6, 6, 36⟩,
  ⟨318, 18, 4, 6, 60⟩,
  ⟨318, 20, 4, 6, 60⟩,
  ⟨318, 32, 6, 4, 36⟩,
  ⟨318, 34, 4, 6, 60⟩,
  ⟨318, 36, 4, 6, 60⟩,
  ⟨318, 40, 4, 6, 60⟩,
  ⟨318, 42, 4, 6, 72⟩,
  ⟨318, 256, 6, 6, 36⟩,
  ⟨318, 258, 4, 6, 60⟩,
  ⟨318, 260, 4, 6, 60⟩,
  ⟨318, 264, 4, 6, 60⟩,
  ⟨318, 266, 4, 8, 70⟩,
  ⟨318, 272, 4, 6, 60⟩,
  ⟨318, 274, 4, 8, 70⟩,
  ⟨318, 276, 4, 8, 68⟩,
  ⟨318, 288, 4, 6, 60⟩,
  ⟨318, 290, 4, 6, 72⟩,
  ⟨318, 292, 4, 8, 70⟩,
  ⟨318, 296, 4, 8, 70⟩,
  ⟨318, 298, 4, 8, 72⟩]

theorem erdos1011PriceS9A4L7Range317Keys : erdos1011PriceS9A4L7Range317Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range317Domain 317 2 := by decide +kernel

theorem erdos1011PriceS9A4L7Range317Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range317Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range317 {R J : Nat}
    (hR : 317 ≤ R ∧ R < 319) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range317Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range317Keys erdos1011PriceS9A4L7Range317Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range317
