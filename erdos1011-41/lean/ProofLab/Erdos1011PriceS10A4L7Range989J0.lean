import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range989J0Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 660))
def erdos1011PriceS10A4L7Range989J0Table : List Erdos1011PriceWitness := [
  ⟨989, 1, 4, 2, 40⟩,
  ⟨989, 4, 4, 2, 40⟩,
  ⟨989, 5, 4, 4, 66⟩,
  ⟨989, 8, 4, 4, 40⟩,
  ⟨989, 9, 4, 4, 66⟩,
  ⟨989, 16, 4, 2, 40⟩,
  ⟨989, 17, 4, 4, 64⟩,
  ⟨989, 20, 4, 4, 64⟩,
  ⟨989, 21, 4, 4, 84⟩,
  ⟨989, 64, 4, 2, 40⟩,
  ⟨989, 68, 4, 4, 64⟩,
  ⟨989, 72, 4, 4, 66⟩,
  ⟨989, 80, 4, 4, 66⟩,
  ⟨989, 84, 4, 4, 84⟩,
  ⟨989, 128, 4, 4, 40⟩,
  ⟨989, 129, 4, 4, 66⟩,
  ⟨989, 132, 4, 4, 66⟩,
  ⟨989, 133, 4, 6, 86⟩,
  ⟨989, 136, 3, 6, 66⟩,
  ⟨989, 137, 3, 6, 82⟩,
  ⟨989, 144, 4, 4, 66⟩,
  ⟨989, 145, 4, 6, 84⟩,
  ⟨989, 148, 4, 6, 84⟩,
  ⟨989, 149, 3, 6, 98⟩,
  ⟨989, 192, 4, 4, 66⟩,
  ⟨989, 196, 4, 6, 84⟩,
  ⟨989, 200, 3, 6, 82⟩,
  ⟨989, 208, 4, 6, 86⟩,
  ⟨989, 212, 3, 6, 98⟩,
  ⟨989, 256, 4, 4, 40⟩,
  ⟨989, 257, 4, 4, 66⟩,
  ⟨989, 260, 4, 4, 66⟩,
  ⟨989, 261, 4, 6, 86⟩,
  ⟨989, 264, 3, 6, 66⟩,
  ⟨989, 265, 3, 6, 82⟩,
  ⟨989, 272, 4, 4, 66⟩,
  ⟨989, 273, 4, 6, 84⟩,
  ⟨989, 276, 4, 6, 84⟩,
  ⟨989, 277, 3, 6, 98⟩,
  ⟨989, 320, 4, 4, 66⟩,
  ⟨989, 324, 4, 6, 84⟩,
  ⟨989, 328, 3, 6, 82⟩,
  ⟨989, 336, 4, 6, 86⟩,
  ⟨989, 340, 3, 6, 98⟩,
  ⟨989, 384, 3, 6, 66⟩,
  ⟨989, 385, 3, 6, 82⟩,
  ⟨989, 388, 3, 6, 82⟩,
  ⟨989, 389, 3, 8, 94⟩,
  ⟨989, 392, 3, 8, 78⟩,
  ⟨989, 393, 2, 8, 88⟩,
  ⟨989, 400, 3, 6, 82⟩,
  ⟨989, 401, 3, 6, 94⟩,
  ⟨989, 404, 3, 6, 94⟩,
  ⟨989, 448, 3, 6, 82⟩,
  ⟨989, 452, 3, 6, 94⟩,
  ⟨989, 456, 2, 8, 88⟩,
  ⟨989, 464, 3, 8, 94⟩,
  ⟨989, 512, 4, 4, 40⟩,
  ⟨989, 513, 4, 4, 66⟩,
  ⟨989, 516, 4, 4, 66⟩,
  ⟨989, 517, 4, 6, 86⟩,
  ⟨989, 520, 3, 6, 66⟩,
  ⟨989, 521, 3, 6, 82⟩,
  ⟨989, 528, 4, 4, 66⟩,
  ⟨989, 529, 4, 6, 84⟩,
  ⟨989, 532, 4, 6, 84⟩,
  ⟨989, 533, 3, 6, 98⟩,
  ⟨989, 576, 4, 4, 66⟩,
  ⟨989, 580, 4, 6, 84⟩,
  ⟨989, 584, 3, 6, 82⟩,
  ⟨989, 592, 4, 6, 86⟩,
  ⟨989, 596, 3, 6, 98⟩,
  ⟨989, 640, 3, 6, 66⟩,
  ⟨989, 641, 3, 6, 82⟩,
  ⟨989, 644, 3, 6, 82⟩,
  ⟨989, 645, 3, 8, 94⟩,
  ⟨989, 648, 3, 8, 78⟩,
  ⟨989, 649, 2, 8, 88⟩,
  ⟨989, 656, 3, 6, 82⟩,
  ⟨989, 657, 3, 6, 94⟩]

theorem erdos1011PriceS10A4L7Range989J0Keys : erdos1011PriceS10A4L7Range989J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range989J0Domain 989 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range989J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range989J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range989J0 {R J : Nat}
    (hR : 989 ≤ R ∧ R < 990) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 0 ≤ J ∧ J < 660)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range989J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range989J0Keys erdos1011PriceS10A4L7Range989J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range989J0
