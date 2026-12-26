import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range445Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range445Table : List Erdos1011PriceWitness := [
  ⟨445, 1, 4, 0, 34⟩,
  ⟨445, 4, 4, 2, 36⟩,
  ⟨445, 5, 4, 2, 56⟩,
  ⟨445, 8, 4, 4, 36⟩,
  ⟨445, 9, 4, 4, 56⟩,
  ⟨445, 16, 4, 4, 36⟩,
  ⟨445, 17, 4, 4, 56⟩,
  ⟨445, 20, 4, 4, 58⟩,
  ⟨445, 21, 4, 4, 72⟩,
  ⟨445, 32, 4, 2, 36⟩,
  ⟨445, 33, 4, 2, 56⟩,
  ⟨445, 36, 4, 4, 56⟩,
  ⟨445, 37, 4, 4, 70⟩,
  ⟨445, 40, 4, 4, 58⟩,
  ⟨445, 41, 4, 4, 72⟩,
  ⟨445, 128, 4, 4, 36⟩,
  ⟨445, 129, 4, 4, 56⟩,
  ⟨445, 132, 4, 4, 58⟩,
  ⟨445, 133, 4, 4, 72⟩,
  ⟨445, 136, 3, 6, 58⟩,
  ⟨445, 137, 3, 6, 70⟩,
  ⟨445, 144, 3, 6, 58⟩,
  ⟨445, 145, 3, 6, 70⟩,
  ⟨445, 148, 3, 6, 71⟩,
  ⟨445, 149, 3, 6, 79⟩,
  ⟨445, 160, 4, 4, 58⟩,
  ⟨445, 161, 4, 4, 72⟩,
  ⟨445, 164, 4, 6, 72⟩,
  ⟨445, 165, 4, 6, 80⟩,
  ⟨445, 168, 3, 6, 71⟩,
  ⟨445, 169, 3, 6, 79⟩,
  ⟨445, 256, 4, 4, 36⟩,
  ⟨445, 257, 4, 4, 56⟩,
  ⟨445, 260, 4, 4, 58⟩,
  ⟨445, 261, 4, 4, 72⟩,
  ⟨445, 264, 3, 6, 58⟩,
  ⟨445, 265, 3, 6, 70⟩,
  ⟨445, 272, 3, 6, 58⟩,
  ⟨445, 273, 3, 6, 70⟩,
  ⟨445, 276, 3, 6, 71⟩,
  ⟨445, 277, 3, 6, 79⟩,
  ⟨445, 288, 4, 4, 58⟩,
  ⟨445, 289, 4, 4, 72⟩,
  ⟨445, 292, 4, 6, 72⟩,
  ⟨445, 293, 4, 6, 80⟩,
  ⟨445, 296, 3, 6, 71⟩,
  ⟨445, 297, 3, 6, 79⟩,
  ⟨445, 384, 3, 6, 56⟩,
  ⟨445, 385, 2, 6, 68⟩,
  ⟨445, 388, 2, 6, 66⟩,
  ⟨445, 389, 2, 6, 74⟩,
  ⟨445, 392, 2, 8, 62⟩,
  ⟨445, 393, 2, 8, 70⟩,
  ⟨445, 400, 2, 8, 62⟩,
  ⟨445, 401, 2, 8, 70⟩,
  ⟨445, 404, 2, 8, 68⟩,
  ⟨445, 416, 2, 6, 66⟩,
  ⟨445, 417, 2, 6, 74⟩,
  ⟨445, 420, 2, 6, 72⟩,
  ⟨445, 424, 2, 8, 68⟩]

theorem erdos1011PriceS9A4L7Range445Keys : erdos1011PriceS9A4L7Range445Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range445Domain 445 1 := by decide +kernel

theorem erdos1011PriceS9A4L7Range445Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range445Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range445 {R J : Nat}
    (hR : 445 ≤ R ∧ R < 446) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range445Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range445Keys erdos1011PriceS9A4L7Range445Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range445
