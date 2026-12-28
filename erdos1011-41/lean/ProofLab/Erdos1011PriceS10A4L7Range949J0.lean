import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range949J0Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 912))
def erdos1011PriceS10A4L7Range949J0Table : List Erdos1011PriceWitness := [
  ⟨949, 1, 6, 2, 46⟩,
  ⟨949, 4, 6, 2, 46⟩,
  ⟨949, 5, 6, 4, 74⟩,
  ⟨949, 16, 6, 4, 48⟩,
  ⟨949, 17, 6, 4, 76⟩,
  ⟨949, 20, 6, 4, 78⟩,
  ⟨949, 21, 6, 4, 96⟩,
  ⟨949, 32, 6, 4, 48⟩,
  ⟨949, 33, 6, 4, 78⟩,
  ⟨949, 36, 6, 4, 76⟩,
  ⟨949, 37, 6, 4, 96⟩,
  ⟨949, 128, 6, 6, 48⟩,
  ⟨949, 129, 4, 6, 78⟩,
  ⟨949, 132, 4, 6, 78⟩,
  ⟨949, 133, 4, 6, 92⟩,
  ⟨949, 144, 4, 6, 78⟩,
  ⟨949, 145, 4, 6, 92⟩,
  ⟨949, 148, 4, 6, 94⟩,
  ⟨949, 149, 4, 6, 102⟩,
  ⟨949, 160, 4, 6, 78⟩,
  ⟨949, 161, 4, 6, 94⟩,
  ⟨949, 164, 4, 6, 92⟩,
  ⟨949, 165, 4, 6, 102⟩,
  ⟨949, 256, 6, 6, 48⟩,
  ⟨949, 257, 4, 6, 78⟩,
  ⟨949, 260, 4, 6, 78⟩,
  ⟨949, 261, 4, 6, 92⟩,
  ⟨949, 272, 4, 6, 78⟩,
  ⟨949, 273, 4, 6, 92⟩,
  ⟨949, 276, 4, 6, 94⟩,
  ⟨949, 277, 4, 6, 102⟩,
  ⟨949, 288, 4, 6, 78⟩,
  ⟨949, 289, 4, 6, 94⟩,
  ⟨949, 292, 4, 6, 92⟩,
  ⟨949, 293, 4, 6, 102⟩,
  ⟨949, 384, 4, 8, 70⟩,
  ⟨949, 385, 4, 8, 86⟩,
  ⟨949, 388, 4, 8, 86⟩,
  ⟨949, 389, 4, 8, 94⟩,
  ⟨949, 400, 4, 8, 84⟩,
  ⟨949, 401, 4, 8, 92⟩,
  ⟨949, 404, 4, 8, 92⟩,
  ⟨949, 416, 4, 8, 84⟩,
  ⟨949, 417, 4, 8, 92⟩,
  ⟨949, 420, 4, 8, 92⟩,
  ⟨949, 512, 6, 6, 48⟩,
  ⟨949, 513, 4, 6, 78⟩,
  ⟨949, 516, 4, 6, 78⟩,
  ⟨949, 517, 4, 6, 92⟩,
  ⟨949, 528, 4, 6, 78⟩,
  ⟨949, 529, 4, 6, 92⟩,
  ⟨949, 532, 4, 6, 94⟩,
  ⟨949, 533, 4, 6, 102⟩,
  ⟨949, 544, 4, 6, 78⟩,
  ⟨949, 545, 4, 6, 94⟩,
  ⟨949, 548, 4, 6, 92⟩,
  ⟨949, 549, 4, 6, 102⟩,
  ⟨949, 640, 4, 8, 70⟩,
  ⟨949, 641, 4, 8, 86⟩,
  ⟨949, 644, 4, 8, 86⟩,
  ⟨949, 645, 4, 8, 94⟩,
  ⟨949, 656, 4, 8, 84⟩,
  ⟨949, 657, 4, 8, 92⟩,
  ⟨949, 660, 4, 8, 92⟩,
  ⟨949, 672, 4, 8, 84⟩,
  ⟨949, 673, 4, 8, 92⟩,
  ⟨949, 676, 4, 8, 92⟩,
  ⟨949, 768, 4, 8, 70⟩,
  ⟨949, 769, 4, 8, 86⟩,
  ⟨949, 772, 4, 8, 86⟩,
  ⟨949, 773, 4, 8, 94⟩,
  ⟨949, 784, 4, 8, 84⟩,
  ⟨949, 785, 4, 8, 92⟩,
  ⟨949, 788, 4, 8, 92⟩,
  ⟨949, 800, 4, 8, 84⟩,
  ⟨949, 801, 4, 8, 92⟩,
  ⟨949, 804, 4, 8, 92⟩,
  ⟨949, 896, 2, 8, 72⟩,
  ⟨949, 897, 2, 8, 76⟩,
  ⟨949, 900, 2, 8, 76⟩]

theorem erdos1011PriceS10A4L7Range949J0Keys : erdos1011PriceS10A4L7Range949J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range949J0Domain 949 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range949J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range949J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range949J0 {R J : Nat}
    (hR : 949 ≤ R ∧ R < 950) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 0 ≤ J ∧ J < 912)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range949J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range949J0Keys erdos1011PriceS10A4L7Range949J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range949J0
