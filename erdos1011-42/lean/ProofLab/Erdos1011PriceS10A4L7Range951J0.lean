import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range951J0Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 660))
def erdos1011PriceS10A4L7Range951J0Table : List Erdos1011PriceWitness := [
  ⟨951, 1, 4, 2, 40⟩,
  ⟨951, 2, 4, 4, 40⟩,
  ⟨951, 4, 4, 2, 40⟩,
  ⟨951, 5, 4, 4, 64⟩,
  ⟨951, 16, 4, 2, 40⟩,
  ⟨951, 17, 4, 4, 64⟩,
  ⟨951, 18, 4, 4, 66⟩,
  ⟨951, 20, 4, 4, 66⟩,
  ⟨951, 21, 4, 4, 84⟩,
  ⟨951, 32, 4, 2, 40⟩,
  ⟨951, 33, 4, 4, 66⟩,
  ⟨951, 34, 4, 4, 66⟩,
  ⟨951, 36, 4, 4, 64⟩,
  ⟨951, 37, 4, 4, 84⟩,
  ⟨951, 128, 4, 4, 40⟩,
  ⟨951, 129, 4, 4, 66⟩,
  ⟨951, 130, 3, 6, 66⟩,
  ⟨951, 132, 4, 4, 66⟩,
  ⟨951, 133, 4, 6, 84⟩,
  ⟨951, 144, 4, 4, 66⟩,
  ⟨951, 145, 4, 6, 84⟩,
  ⟨951, 146, 3, 6, 82⟩,
  ⟨951, 148, 4, 6, 86⟩,
  ⟨951, 149, 3, 6, 98⟩,
  ⟨951, 160, 4, 4, 66⟩,
  ⟨951, 161, 4, 6, 86⟩,
  ⟨951, 162, 3, 6, 82⟩,
  ⟨951, 164, 4, 6, 84⟩,
  ⟨951, 165, 3, 6, 98⟩,
  ⟨951, 256, 4, 4, 40⟩,
  ⟨951, 257, 4, 4, 66⟩,
  ⟨951, 258, 3, 6, 66⟩,
  ⟨951, 260, 4, 4, 66⟩,
  ⟨951, 261, 4, 6, 84⟩,
  ⟨951, 272, 4, 4, 66⟩,
  ⟨951, 273, 4, 6, 84⟩,
  ⟨951, 274, 3, 6, 82⟩,
  ⟨951, 276, 4, 6, 86⟩,
  ⟨951, 277, 3, 6, 98⟩,
  ⟨951, 288, 4, 4, 66⟩,
  ⟨951, 289, 4, 6, 86⟩,
  ⟨951, 290, 3, 6, 82⟩,
  ⟨951, 292, 4, 6, 84⟩,
  ⟨951, 293, 3, 6, 98⟩,
  ⟨951, 384, 3, 6, 66⟩,
  ⟨951, 385, 3, 6, 82⟩,
  ⟨951, 386, 3, 8, 78⟩,
  ⟨951, 388, 3, 6, 82⟩,
  ⟨951, 389, 3, 6, 94⟩,
  ⟨951, 400, 3, 6, 82⟩,
  ⟨951, 401, 3, 6, 94⟩,
  ⟨951, 402, 2, 8, 88⟩,
  ⟨951, 404, 3, 8, 94⟩,
  ⟨951, 416, 3, 6, 82⟩,
  ⟨951, 417, 3, 8, 94⟩,
  ⟨951, 418, 2, 8, 88⟩,
  ⟨951, 420, 3, 6, 94⟩,
  ⟨951, 512, 4, 4, 40⟩,
  ⟨951, 513, 4, 4, 66⟩,
  ⟨951, 514, 3, 6, 66⟩,
  ⟨951, 516, 4, 4, 66⟩,
  ⟨951, 517, 4, 6, 84⟩,
  ⟨951, 528, 4, 4, 66⟩,
  ⟨951, 529, 4, 6, 84⟩,
  ⟨951, 530, 3, 6, 82⟩,
  ⟨951, 532, 4, 6, 86⟩,
  ⟨951, 533, 3, 6, 98⟩,
  ⟨951, 544, 4, 4, 66⟩,
  ⟨951, 545, 4, 6, 86⟩,
  ⟨951, 546, 3, 6, 82⟩,
  ⟨951, 548, 4, 6, 84⟩,
  ⟨951, 549, 3, 6, 98⟩,
  ⟨951, 640, 3, 6, 66⟩,
  ⟨951, 641, 3, 6, 82⟩,
  ⟨951, 642, 3, 8, 78⟩,
  ⟨951, 644, 3, 6, 82⟩,
  ⟨951, 645, 3, 6, 94⟩,
  ⟨951, 656, 3, 6, 82⟩,
  ⟨951, 657, 3, 6, 94⟩,
  ⟨951, 658, 2, 8, 88⟩]

theorem erdos1011PriceS10A4L7Range951J0Keys : erdos1011PriceS10A4L7Range951J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range951J0Domain 951 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range951J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range951J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range951J0 {R J : Nat}
    (hR : 951 ≤ R ∧ R < 952) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 0 ≤ J ∧ J < 660)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range951J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range951J0Keys erdos1011PriceS10A4L7Range951J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range951J0
