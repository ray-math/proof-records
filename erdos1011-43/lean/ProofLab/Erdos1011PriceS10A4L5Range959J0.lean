import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range959J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 424))
def erdos1011PriceS10A4L5Range959J0Table : List Erdos1011PriceWitness := [
  ⟨959, 1, 3, 3, 36⟩,
  ⟨959, 2, 3, 3, 36⟩,
  ⟨959, 4, 3, 3, 36⟩,
  ⟨959, 5, 3, 5, 60⟩,
  ⟨959, 8, 3, 3, 36⟩,
  ⟨959, 9, 3, 5, 60⟩,
  ⟨959, 10, 3, 5, 60⟩,
  ⟨959, 16, 3, 3, 36⟩,
  ⟨959, 18, 3, 5, 60⟩,
  ⟨959, 20, 3, 5, 60⟩,
  ⟨959, 32, 3, 3, 36⟩,
  ⟨959, 33, 3, 5, 60⟩,
  ⟨959, 34, 3, 5, 60⟩,
  ⟨959, 36, 3, 5, 60⟩,
  ⟨959, 37, 3, 6, 80⟩,
  ⟨959, 40, 3, 5, 60⟩,
  ⟨959, 41, 3, 6, 80⟩,
  ⟨959, 42, 3, 6, 80⟩,
  ⟨959, 48, 3, 5, 60⟩,
  ⟨959, 50, 3, 6, 80⟩,
  ⟨959, 52, 3, 6, 80⟩,
  ⟨959, 128, 3, 3, 36⟩,
  ⟨959, 129, 3, 5, 60⟩,
  ⟨959, 130, 3, 5, 60⟩,
  ⟨959, 132, 3, 5, 60⟩,
  ⟨959, 133, 3, 6, 80⟩,
  ⟨959, 136, 3, 5, 60⟩,
  ⟨959, 137, 3, 6, 80⟩,
  ⟨959, 138, 3, 6, 80⟩,
  ⟨959, 144, 3, 5, 60⟩,
  ⟨959, 146, 3, 6, 80⟩,
  ⟨959, 148, 3, 6, 80⟩,
  ⟨959, 160, 3, 5, 60⟩,
  ⟨959, 161, 3, 6, 80⟩,
  ⟨959, 162, 3, 6, 80⟩,
  ⟨959, 164, 3, 6, 80⟩,
  ⟨959, 165, 3, 8, 97⟩,
  ⟨959, 168, 3, 6, 80⟩,
  ⟨959, 169, 3, 8, 97⟩,
  ⟨959, 170, 3, 8, 97⟩,
  ⟨959, 176, 3, 6, 80⟩,
  ⟨959, 178, 3, 8, 97⟩,
  ⟨959, 180, 3, 8, 97⟩,
  ⟨959, 256, 3, 3, 36⟩,
  ⟨959, 257, 3, 5, 60⟩,
  ⟨959, 258, 3, 5, 60⟩,
  ⟨959, 260, 3, 5, 60⟩,
  ⟨959, 261, 3, 6, 80⟩,
  ⟨959, 264, 3, 5, 60⟩,
  ⟨959, 265, 3, 6, 80⟩,
  ⟨959, 266, 3, 6, 80⟩,
  ⟨959, 272, 3, 5, 60⟩,
  ⟨959, 274, 3, 6, 80⟩,
  ⟨959, 276, 3, 6, 80⟩,
  ⟨959, 288, 3, 5, 60⟩,
  ⟨959, 289, 3, 6, 80⟩,
  ⟨959, 290, 3, 6, 80⟩,
  ⟨959, 292, 3, 6, 80⟩,
  ⟨959, 293, 3, 8, 97⟩,
  ⟨959, 296, 3, 6, 80⟩,
  ⟨959, 297, 3, 8, 97⟩,
  ⟨959, 298, 3, 8, 97⟩,
  ⟨959, 304, 3, 6, 80⟩,
  ⟨959, 306, 3, 8, 97⟩,
  ⟨959, 308, 3, 8, 97⟩,
  ⟨959, 384, 3, 5, 60⟩,
  ⟨959, 385, 3, 6, 80⟩,
  ⟨959, 386, 3, 6, 80⟩,
  ⟨959, 388, 3, 6, 80⟩,
  ⟨959, 389, 3, 8, 97⟩,
  ⟨959, 392, 3, 6, 80⟩,
  ⟨959, 393, 3, 8, 97⟩,
  ⟨959, 394, 3, 8, 97⟩,
  ⟨959, 400, 3, 6, 80⟩,
  ⟨959, 402, 3, 8, 97⟩,
  ⟨959, 404, 3, 8, 97⟩,
  ⟨959, 416, 3, 6, 80⟩,
  ⟨959, 417, 3, 8, 97⟩,
  ⟨959, 418, 3, 8, 97⟩,
  ⟨959, 420, 3, 8, 97⟩]

theorem erdos1011PriceS10A4L5Range959J0Keys : erdos1011PriceS10A4L5Range959J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range959J0Domain 959 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range959J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range959J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range959J0 {R J : Nat}
    (hR : 959 ≤ R ∧ R < 960) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 424)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range959J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range959J0Keys erdos1011PriceS10A4L5Range959J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range959J0
