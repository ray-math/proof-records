import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range447J0Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 424))
def erdos1011PriceS9A4L5Range447J0Table : List Erdos1011PriceWitness := [
  ⟨447, 1, 3, 3, 32⟩,
  ⟨447, 2, 3, 3, 32⟩,
  ⟨447, 4, 3, 3, 32⟩,
  ⟨447, 5, 3, 5, 53⟩,
  ⟨447, 8, 3, 3, 32⟩,
  ⟨447, 9, 3, 5, 53⟩,
  ⟨447, 10, 3, 5, 53⟩,
  ⟨447, 16, 3, 3, 32⟩,
  ⟨447, 18, 3, 5, 53⟩,
  ⟨447, 20, 3, 5, 53⟩,
  ⟨447, 32, 3, 3, 32⟩,
  ⟨447, 33, 3, 5, 53⟩,
  ⟨447, 34, 3, 5, 53⟩,
  ⟨447, 36, 3, 5, 53⟩,
  ⟨447, 37, 3, 6, 70⟩,
  ⟨447, 40, 3, 5, 53⟩,
  ⟨447, 41, 3, 6, 70⟩,
  ⟨447, 42, 3, 6, 70⟩,
  ⟨447, 48, 3, 5, 53⟩,
  ⟨447, 50, 3, 6, 70⟩,
  ⟨447, 52, 3, 6, 70⟩,
  ⟨447, 128, 3, 3, 32⟩,
  ⟨447, 129, 3, 5, 53⟩,
  ⟨447, 130, 3, 5, 53⟩,
  ⟨447, 132, 3, 5, 53⟩,
  ⟨447, 133, 3, 6, 70⟩,
  ⟨447, 136, 3, 5, 53⟩,
  ⟨447, 137, 3, 6, 70⟩,
  ⟨447, 138, 3, 6, 70⟩,
  ⟨447, 144, 3, 5, 53⟩,
  ⟨447, 146, 3, 6, 70⟩,
  ⟨447, 148, 3, 6, 70⟩,
  ⟨447, 160, 3, 5, 53⟩,
  ⟨447, 161, 3, 6, 70⟩,
  ⟨447, 162, 3, 6, 70⟩,
  ⟨447, 164, 3, 6, 70⟩,
  ⟨447, 165, 3, 8, 84⟩,
  ⟨447, 168, 3, 6, 70⟩,
  ⟨447, 169, 3, 8, 84⟩,
  ⟨447, 170, 3, 8, 84⟩,
  ⟨447, 176, 3, 6, 70⟩,
  ⟨447, 178, 3, 8, 84⟩,
  ⟨447, 180, 3, 8, 84⟩,
  ⟨447, 256, 3, 3, 32⟩,
  ⟨447, 257, 3, 5, 53⟩,
  ⟨447, 258, 3, 5, 53⟩,
  ⟨447, 260, 3, 5, 53⟩,
  ⟨447, 261, 3, 6, 70⟩,
  ⟨447, 264, 3, 5, 53⟩,
  ⟨447, 265, 3, 6, 70⟩,
  ⟨447, 266, 3, 6, 70⟩,
  ⟨447, 272, 3, 5, 53⟩,
  ⟨447, 274, 3, 6, 70⟩,
  ⟨447, 276, 3, 6, 70⟩,
  ⟨447, 288, 3, 5, 53⟩,
  ⟨447, 289, 3, 6, 70⟩,
  ⟨447, 290, 3, 6, 70⟩,
  ⟨447, 292, 3, 6, 70⟩,
  ⟨447, 293, 3, 8, 84⟩,
  ⟨447, 296, 3, 6, 70⟩,
  ⟨447, 297, 3, 8, 84⟩,
  ⟨447, 298, 3, 8, 84⟩,
  ⟨447, 304, 3, 6, 70⟩,
  ⟨447, 306, 3, 8, 84⟩,
  ⟨447, 308, 3, 8, 84⟩,
  ⟨447, 384, 3, 5, 53⟩,
  ⟨447, 385, 3, 6, 70⟩,
  ⟨447, 386, 3, 6, 70⟩,
  ⟨447, 388, 3, 6, 70⟩,
  ⟨447, 389, 3, 8, 84⟩,
  ⟨447, 392, 3, 6, 70⟩,
  ⟨447, 393, 3, 8, 84⟩,
  ⟨447, 394, 3, 8, 84⟩,
  ⟨447, 400, 3, 6, 70⟩,
  ⟨447, 402, 3, 8, 84⟩,
  ⟨447, 404, 3, 8, 84⟩,
  ⟨447, 416, 2, 6, 70⟩,
  ⟨447, 417, 2, 8, 78⟩,
  ⟨447, 418, 2, 8, 78⟩,
  ⟨447, 420, 2, 8, 78⟩]

theorem erdos1011PriceS9A4L5Range447J0Keys : erdos1011PriceS9A4L5Range447J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range447J0Domain 447 1 := by decide +kernel

theorem erdos1011PriceS9A4L5Range447J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range447J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range447J0 {R J : Nat}
    (hR : 447 ≤ R ∧ R < 448) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hJrange : 0 ≤ J ∧ J < 424)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A4L5Range447J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range447J0Keys erdos1011PriceS9A4L5Range447J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range447J0
