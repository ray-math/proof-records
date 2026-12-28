import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range951J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 645))
def erdos1011PriceS10A4L5Range951J0Table : List Erdos1011PriceWitness := [
  ⟨951, 1, 4, 4, 44⟩,
  ⟨951, 2, 4, 4, 44⟩,
  ⟨951, 4, 4, 2, 44⟩,
  ⟨951, 5, 4, 4, 70⟩,
  ⟨951, 16, 4, 2, 44⟩,
  ⟨951, 18, 4, 4, 70⟩,
  ⟨951, 20, 4, 4, 70⟩,
  ⟨951, 32, 4, 4, 44⟩,
  ⟨951, 33, 4, 6, 70⟩,
  ⟨951, 34, 4, 6, 70⟩,
  ⟨951, 36, 4, 4, 70⟩,
  ⟨951, 37, 4, 6, 90⟩,
  ⟨951, 48, 4, 4, 70⟩,
  ⟨951, 50, 4, 6, 90⟩,
  ⟨951, 52, 4, 6, 90⟩,
  ⟨951, 128, 4, 4, 44⟩,
  ⟨951, 129, 4, 6, 70⟩,
  ⟨951, 130, 4, 6, 70⟩,
  ⟨951, 132, 4, 4, 70⟩,
  ⟨951, 133, 4, 6, 90⟩,
  ⟨951, 144, 4, 4, 70⟩,
  ⟨951, 146, 4, 6, 90⟩,
  ⟨951, 148, 4, 6, 90⟩,
  ⟨951, 160, 4, 6, 70⟩,
  ⟨951, 161, 4, 8, 90⟩,
  ⟨951, 162, 4, 8, 90⟩,
  ⟨951, 164, 4, 6, 90⟩,
  ⟨951, 165, 3, 8, 102⟩,
  ⟨951, 176, 4, 6, 90⟩,
  ⟨951, 178, 3, 8, 102⟩,
  ⟨951, 180, 4, 8, 104⟩,
  ⟨951, 256, 4, 4, 44⟩,
  ⟨951, 257, 4, 6, 70⟩,
  ⟨951, 258, 4, 6, 70⟩,
  ⟨951, 260, 4, 4, 70⟩,
  ⟨951, 261, 4, 6, 90⟩,
  ⟨951, 272, 4, 4, 70⟩,
  ⟨951, 274, 4, 6, 90⟩,
  ⟨951, 276, 4, 6, 90⟩,
  ⟨951, 288, 4, 6, 70⟩,
  ⟨951, 289, 4, 8, 90⟩,
  ⟨951, 290, 4, 8, 90⟩,
  ⟨951, 292, 4, 6, 90⟩,
  ⟨951, 293, 3, 8, 102⟩,
  ⟨951, 304, 4, 6, 90⟩,
  ⟨951, 306, 3, 8, 102⟩,
  ⟨951, 308, 4, 8, 104⟩,
  ⟨951, 384, 4, 6, 70⟩,
  ⟨951, 385, 4, 8, 90⟩,
  ⟨951, 386, 4, 8, 90⟩,
  ⟨951, 388, 4, 6, 90⟩,
  ⟨951, 389, 3, 8, 102⟩,
  ⟨951, 400, 4, 6, 90⟩,
  ⟨951, 402, 3, 8, 102⟩,
  ⟨951, 404, 4, 8, 104⟩,
  ⟨951, 416, 3, 8, 90⟩,
  ⟨951, 417, 3, 8, 94⟩,
  ⟨951, 418, 3, 8, 94⟩,
  ⟨951, 420, 3, 8, 100⟩,
  ⟨951, 432, 3, 8, 100⟩,
  ⟨951, 512, 4, 4, 44⟩,
  ⟨951, 513, 4, 6, 70⟩,
  ⟨951, 514, 4, 6, 70⟩,
  ⟨951, 516, 4, 4, 70⟩,
  ⟨951, 517, 4, 6, 90⟩,
  ⟨951, 528, 4, 4, 70⟩,
  ⟨951, 530, 4, 6, 90⟩,
  ⟨951, 532, 4, 6, 90⟩,
  ⟨951, 544, 4, 6, 70⟩,
  ⟨951, 545, 4, 8, 90⟩,
  ⟨951, 546, 4, 8, 90⟩,
  ⟨951, 548, 4, 6, 90⟩,
  ⟨951, 549, 3, 8, 102⟩,
  ⟨951, 560, 4, 6, 90⟩,
  ⟨951, 562, 3, 8, 102⟩,
  ⟨951, 564, 4, 8, 104⟩,
  ⟨951, 640, 4, 6, 70⟩,
  ⟨951, 641, 4, 8, 90⟩,
  ⟨951, 642, 4, 8, 90⟩,
  ⟨951, 644, 4, 6, 90⟩]

theorem erdos1011PriceS10A4L5Range951J0Keys : erdos1011PriceS10A4L5Range951J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range951J0Domain 951 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range951J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range951J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range951J0 {R J : Nat}
    (hR : 951 ≤ R ∧ R < 952) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 645)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range951J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range951J0Keys erdos1011PriceS10A4L5Range951J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range951J0
