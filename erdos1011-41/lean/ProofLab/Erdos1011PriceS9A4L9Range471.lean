import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range471Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range471Table : List Erdos1011PriceWitness := [
  ⟨471, 1, 4, 4, 36⟩,
  ⟨471, 2, 4, 4, 36⟩,
  ⟨471, 4, 4, 2, 36⟩,
  ⟨471, 5, 4, 4, 58⟩,
  ⟨471, 16, 4, 0, 34⟩,
  ⟨471, 17, 4, 4, 56⟩,
  ⟨471, 18, 4, 4, 56⟩,
  ⟨471, 20, 4, 2, 56⟩,
  ⟨471, 21, 4, 4, 72⟩,
  ⟨471, 64, 4, 2, 36⟩,
  ⟨471, 65, 4, 4, 58⟩,
  ⟨471, 66, 4, 4, 58⟩,
  ⟨471, 68, 4, 4, 56⟩,
  ⟨471, 69, 4, 6, 72⟩,
  ⟨471, 80, 4, 2, 56⟩,
  ⟨471, 81, 4, 4, 72⟩,
  ⟨471, 82, 3, 5, 72⟩,
  ⟨471, 84, 4, 4, 70⟩,
  ⟨471, 85, 4, 6, 80⟩,
  ⟨471, 128, 4, 4, 36⟩,
  ⟨471, 129, 3, 6, 58⟩,
  ⟨471, 130, 3, 6, 56⟩,
  ⟨471, 132, 4, 4, 58⟩,
  ⟨471, 133, 3, 6, 71⟩,
  ⟨471, 144, 4, 4, 56⟩,
  ⟨471, 145, 3, 6, 70⟩,
  ⟨471, 146, 3, 6, 68⟩,
  ⟨471, 148, 3, 5, 72⟩,
  ⟨471, 149, 3, 6, 79⟩,
  ⟨471, 256, 4, 4, 36⟩,
  ⟨471, 258, 3, 6, 58⟩,
  ⟨471, 260, 4, 4, 58⟩,
  ⟨471, 272, 4, 4, 56⟩,
  ⟨471, 274, 3, 6, 70⟩,
  ⟨471, 276, 4, 4, 72⟩,
  ⟨471, 320, 4, 4, 58⟩,
  ⟨471, 322, 3, 6, 71⟩,
  ⟨471, 324, 4, 6, 72⟩,
  ⟨471, 336, 4, 4, 72⟩,
  ⟨471, 338, 3, 6, 79⟩,
  ⟨471, 340, 4, 6, 80⟩,
  ⟨472, 8, 6, 6, 32⟩,
  ⟨472, 16, 6, 4, 32⟩,
  ⟨472, 64, 6, 4, 32⟩,
  ⟨472, 72, 6, 6, 50⟩,
  ⟨472, 80, 6, 6, 52⟩,
  ⟨472, 128, 6, 6, 32⟩,
  ⟨472, 136, 4, 8, 48⟩,
  ⟨472, 144, 4, 6, 50⟩,
  ⟨472, 256, 6, 6, 32⟩,
  ⟨472, 264, 6, 6, 52⟩,
  ⟨472, 272, 6, 6, 50⟩,
  ⟨472, 320, 6, 6, 50⟩,
  ⟨472, 328, 4, 6, 60⟩,
  ⟨472, 336, 6, 6, 62⟩,
  ⟨473, 1, 4, 4, 36⟩,
  ⟨473, 8, 4, 4, 36⟩,
  ⟨473, 9, 4, 6, 52⟩,
  ⟨473, 16, 6, 4, 34⟩,
  ⟨473, 17, 4, 4, 54⟩,
  ⟨473, 64, 6, 4, 34⟩,
  ⟨473, 65, 4, 4, 54⟩,
  ⟨473, 72, 4, 4, 54⟩,
  ⟨473, 73, 4, 6, 62⟩,
  ⟨473, 80, 4, 4, 56⟩,
  ⟨473, 81, 4, 6, 66⟩,
  ⟨473, 128, 4, 6, 34⟩,
  ⟨473, 129, 4, 6, 52⟩,
  ⟨473, 136, 4, 6, 52⟩,
  ⟨473, 137, 3, 6, 64⟩,
  ⟨473, 144, 4, 6, 52⟩,
  ⟨473, 145, 4, 6, 64⟩,
  ⟨473, 256, 4, 6, 34⟩,
  ⟨473, 264, 4, 6, 52⟩,
  ⟨473, 272, 4, 6, 52⟩,
  ⟨473, 320, 4, 6, 52⟩,
  ⟨473, 328, 4, 6, 64⟩,
  ⟨473, 336, 4, 6, 66⟩]

theorem erdos1011PriceS9A4L9Range471Keys : erdos1011PriceS9A4L9Range471Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range471Domain 471 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range471Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range471Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range471 {R J : Nat}
    (hR : 471 ≤ R ∧ R < 474) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range471Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range471Keys erdos1011PriceS9A4L9Range471Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range471
