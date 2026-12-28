import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range895J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 360))
def erdos1011PriceS10A4L5Range895J0Table : List Erdos1011PriceWitness := [
  ⟨895, 1, 3, 3, 36⟩,
  ⟨895, 2, 3, 3, 36⟩,
  ⟨895, 4, 3, 3, 36⟩,
  ⟨895, 5, 3, 5, 60⟩,
  ⟨895, 8, 3, 3, 36⟩,
  ⟨895, 9, 3, 5, 60⟩,
  ⟨895, 10, 3, 5, 60⟩,
  ⟨895, 16, 3, 3, 36⟩,
  ⟨895, 18, 3, 5, 60⟩,
  ⟨895, 20, 3, 5, 60⟩,
  ⟨895, 32, 3, 3, 36⟩,
  ⟨895, 33, 3, 5, 60⟩,
  ⟨895, 34, 3, 5, 60⟩,
  ⟨895, 36, 3, 5, 60⟩,
  ⟨895, 37, 3, 6, 80⟩,
  ⟨895, 40, 3, 5, 60⟩,
  ⟨895, 41, 3, 6, 80⟩,
  ⟨895, 42, 3, 6, 80⟩,
  ⟨895, 48, 3, 5, 60⟩,
  ⟨895, 50, 3, 6, 80⟩,
  ⟨895, 52, 3, 6, 80⟩,
  ⟨895, 64, 3, 3, 36⟩,
  ⟨895, 65, 3, 5, 60⟩,
  ⟨895, 66, 3, 5, 60⟩,
  ⟨895, 68, 3, 5, 60⟩,
  ⟨895, 69, 3, 6, 80⟩,
  ⟨895, 72, 3, 5, 60⟩,
  ⟨895, 73, 3, 6, 80⟩,
  ⟨895, 74, 3, 6, 80⟩,
  ⟨895, 80, 3, 5, 60⟩,
  ⟨895, 82, 3, 6, 80⟩,
  ⟨895, 84, 3, 6, 80⟩,
  ⟨895, 96, 3, 5, 60⟩,
  ⟨895, 97, 3, 6, 80⟩,
  ⟨895, 98, 3, 6, 80⟩,
  ⟨895, 100, 3, 6, 80⟩,
  ⟨895, 101, 3, 8, 97⟩,
  ⟨895, 104, 3, 6, 80⟩,
  ⟨895, 105, 3, 8, 97⟩,
  ⟨895, 106, 3, 8, 97⟩,
  ⟨895, 112, 3, 6, 80⟩,
  ⟨895, 114, 3, 8, 97⟩,
  ⟨895, 116, 3, 8, 97⟩,
  ⟨895, 256, 3, 3, 36⟩,
  ⟨895, 257, 3, 5, 60⟩,
  ⟨895, 258, 3, 5, 60⟩,
  ⟨895, 260, 3, 5, 60⟩,
  ⟨895, 261, 3, 6, 80⟩,
  ⟨895, 264, 3, 5, 60⟩,
  ⟨895, 265, 3, 6, 80⟩,
  ⟨895, 266, 3, 6, 80⟩,
  ⟨895, 272, 3, 5, 60⟩,
  ⟨895, 274, 3, 6, 80⟩,
  ⟨895, 276, 3, 6, 80⟩,
  ⟨895, 288, 3, 5, 60⟩,
  ⟨895, 289, 3, 6, 80⟩,
  ⟨895, 290, 3, 6, 80⟩,
  ⟨895, 292, 3, 6, 80⟩,
  ⟨895, 293, 3, 8, 97⟩,
  ⟨895, 296, 3, 6, 80⟩,
  ⟨895, 297, 3, 8, 97⟩,
  ⟨895, 298, 3, 8, 97⟩,
  ⟨895, 304, 3, 6, 80⟩,
  ⟨895, 306, 3, 8, 97⟩,
  ⟨895, 308, 3, 8, 97⟩,
  ⟨895, 320, 3, 5, 60⟩,
  ⟨895, 321, 3, 6, 80⟩,
  ⟨895, 322, 3, 6, 80⟩,
  ⟨895, 324, 3, 6, 80⟩,
  ⟨895, 325, 3, 8, 97⟩,
  ⟨895, 328, 3, 6, 80⟩,
  ⟨895, 329, 3, 8, 97⟩,
  ⟨895, 330, 3, 8, 97⟩,
  ⟨895, 336, 3, 6, 80⟩,
  ⟨895, 338, 3, 8, 97⟩,
  ⟨895, 340, 3, 8, 97⟩,
  ⟨895, 352, 3, 6, 80⟩,
  ⟨895, 353, 3, 8, 97⟩,
  ⟨895, 354, 3, 8, 97⟩,
  ⟨895, 356, 3, 8, 97⟩]

theorem erdos1011PriceS10A4L5Range895J0Keys : erdos1011PriceS10A4L5Range895J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range895J0Domain 895 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range895J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range895J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range895J0 {R J : Nat}
    (hR : 895 ≤ R ∧ R < 896) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 360)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range895J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range895J0Keys erdos1011PriceS10A4L5Range895J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range895J0
