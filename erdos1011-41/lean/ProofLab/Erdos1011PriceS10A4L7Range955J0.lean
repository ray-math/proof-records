import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range955J0Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 658))
def erdos1011PriceS10A4L7Range955J0Table : List Erdos1011PriceWitness := [
  ⟨955, 1, 4, 2, 40⟩,
  ⟨955, 2, 4, 2, 40⟩,
  ⟨955, 8, 4, 2, 40⟩,
  ⟨955, 9, 4, 4, 64⟩,
  ⟨955, 10, 4, 4, 66⟩,
  ⟨955, 16, 4, 4, 40⟩,
  ⟨955, 17, 4, 4, 66⟩,
  ⟨955, 18, 4, 4, 66⟩,
  ⟨955, 32, 4, 2, 40⟩,
  ⟨955, 33, 4, 4, 66⟩,
  ⟨955, 34, 4, 4, 64⟩,
  ⟨955, 40, 4, 4, 64⟩,
  ⟨955, 41, 4, 4, 84⟩,
  ⟨955, 42, 4, 4, 84⟩,
  ⟨955, 128, 4, 4, 40⟩,
  ⟨955, 129, 4, 4, 66⟩,
  ⟨955, 130, 4, 4, 66⟩,
  ⟨955, 136, 4, 4, 66⟩,
  ⟨955, 137, 4, 6, 84⟩,
  ⟨955, 138, 4, 6, 86⟩,
  ⟨955, 144, 3, 6, 66⟩,
  ⟨955, 145, 3, 6, 82⟩,
  ⟨955, 146, 3, 6, 82⟩,
  ⟨955, 160, 4, 4, 66⟩,
  ⟨955, 161, 4, 6, 86⟩,
  ⟨955, 162, 4, 6, 84⟩,
  ⟨955, 168, 4, 6, 84⟩,
  ⟨955, 169, 3, 6, 98⟩,
  ⟨955, 170, 3, 6, 98⟩,
  ⟨955, 256, 4, 4, 40⟩,
  ⟨955, 257, 4, 4, 66⟩,
  ⟨955, 258, 4, 4, 66⟩,
  ⟨955, 264, 4, 4, 66⟩,
  ⟨955, 265, 4, 6, 84⟩,
  ⟨955, 266, 4, 6, 86⟩,
  ⟨955, 272, 3, 6, 66⟩,
  ⟨955, 273, 3, 6, 82⟩,
  ⟨955, 274, 3, 6, 82⟩,
  ⟨955, 288, 4, 4, 66⟩,
  ⟨955, 289, 4, 6, 86⟩,
  ⟨955, 290, 4, 6, 84⟩,
  ⟨955, 296, 4, 6, 84⟩,
  ⟨955, 297, 3, 6, 98⟩,
  ⟨955, 298, 3, 6, 98⟩,
  ⟨955, 384, 3, 6, 66⟩,
  ⟨955, 385, 3, 6, 82⟩,
  ⟨955, 386, 3, 6, 82⟩,
  ⟨955, 392, 3, 6, 82⟩,
  ⟨955, 393, 3, 6, 94⟩,
  ⟨955, 394, 3, 8, 94⟩,
  ⟨955, 400, 3, 8, 78⟩,
  ⟨955, 401, 2, 8, 88⟩,
  ⟨955, 402, 2, 8, 88⟩,
  ⟨955, 416, 3, 6, 82⟩,
  ⟨955, 417, 3, 8, 94⟩,
  ⟨955, 418, 3, 6, 94⟩,
  ⟨955, 424, 3, 6, 94⟩,
  ⟨955, 512, 4, 4, 40⟩,
  ⟨955, 513, 4, 4, 66⟩,
  ⟨955, 514, 4, 4, 66⟩,
  ⟨955, 520, 4, 4, 66⟩,
  ⟨955, 521, 4, 6, 84⟩,
  ⟨955, 522, 4, 6, 86⟩,
  ⟨955, 528, 3, 6, 66⟩,
  ⟨955, 529, 3, 6, 82⟩,
  ⟨955, 530, 3, 6, 82⟩,
  ⟨955, 544, 4, 4, 66⟩,
  ⟨955, 545, 4, 6, 86⟩,
  ⟨955, 546, 4, 6, 84⟩,
  ⟨955, 552, 4, 6, 84⟩,
  ⟨955, 553, 3, 6, 98⟩,
  ⟨955, 554, 3, 6, 98⟩,
  ⟨955, 640, 3, 6, 66⟩,
  ⟨955, 641, 3, 6, 82⟩,
  ⟨955, 642, 3, 6, 82⟩,
  ⟨955, 648, 3, 6, 82⟩,
  ⟨955, 649, 3, 6, 94⟩,
  ⟨955, 650, 3, 8, 94⟩,
  ⟨955, 656, 3, 8, 78⟩,
  ⟨955, 657, 2, 8, 88⟩]

theorem erdos1011PriceS10A4L7Range955J0Keys : erdos1011PriceS10A4L7Range955J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range955J0Domain 955 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range955J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range955J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range955J0 {R J : Nat}
    (hR : 955 ≤ R ∧ R < 956) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 0 ≤ J ∧ J < 658)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range955J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range955J0Keys erdos1011PriceS10A4L7Range955J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range955J0
