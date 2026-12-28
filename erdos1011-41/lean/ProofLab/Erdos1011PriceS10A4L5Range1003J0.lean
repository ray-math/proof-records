import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1003J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 456))
def erdos1011PriceS10A4L5Range1003J0Table : List Erdos1011PriceWitness := [
  ⟨1003, 1, 4, 2, 42⟩,
  ⟨1003, 2, 4, 2, 42⟩,
  ⟨1003, 8, 4, 0, 40⟩,
  ⟨1003, 9, 4, 2, 66⟩,
  ⟨1003, 10, 4, 2, 66⟩,
  ⟨1003, 32, 4, 4, 42⟩,
  ⟨1003, 33, 4, 4, 68⟩,
  ⟨1003, 34, 4, 4, 68⟩,
  ⟨1003, 40, 4, 4, 66⟩,
  ⟨1003, 41, 4, 4, 86⟩,
  ⟨1003, 42, 4, 4, 86⟩,
  ⟨1003, 64, 4, 4, 42⟩,
  ⟨1003, 65, 4, 4, 68⟩,
  ⟨1003, 66, 4, 4, 68⟩,
  ⟨1003, 72, 4, 4, 66⟩,
  ⟨1003, 73, 4, 4, 86⟩,
  ⟨1003, 74, 4, 4, 86⟩,
  ⟨1003, 96, 4, 6, 68⟩,
  ⟨1003, 97, 4, 6, 88⟩,
  ⟨1003, 98, 4, 6, 88⟩,
  ⟨1003, 104, 4, 6, 86⟩,
  ⟨1003, 105, 3, 6, 100⟩,
  ⟨1003, 106, 3, 6, 100⟩,
  ⟨1003, 128, 4, 4, 42⟩,
  ⟨1003, 129, 4, 4, 68⟩,
  ⟨1003, 130, 4, 4, 68⟩,
  ⟨1003, 136, 4, 4, 66⟩,
  ⟨1003, 137, 4, 4, 86⟩,
  ⟨1003, 138, 4, 4, 86⟩,
  ⟨1003, 160, 4, 6, 68⟩,
  ⟨1003, 161, 4, 6, 88⟩,
  ⟨1003, 162, 4, 6, 88⟩,
  ⟨1003, 168, 4, 6, 86⟩,
  ⟨1003, 169, 3, 6, 100⟩,
  ⟨1003, 170, 3, 6, 100⟩,
  ⟨1003, 192, 4, 6, 68⟩,
  ⟨1003, 193, 4, 6, 88⟩,
  ⟨1003, 194, 4, 6, 88⟩,
  ⟨1003, 200, 4, 6, 86⟩,
  ⟨1003, 201, 3, 6, 100⟩,
  ⟨1003, 202, 3, 6, 100⟩,
  ⟨1003, 224, 3, 8, 83⟩,
  ⟨1003, 225, 3, 8, 93⟩,
  ⟨1003, 226, 3, 8, 93⟩,
  ⟨1003, 232, 3, 8, 94⟩,
  ⟨1003, 256, 4, 4, 42⟩,
  ⟨1003, 257, 4, 4, 68⟩,
  ⟨1003, 258, 4, 4, 68⟩,
  ⟨1003, 264, 4, 4, 66⟩,
  ⟨1003, 265, 4, 4, 86⟩,
  ⟨1003, 266, 4, 4, 86⟩,
  ⟨1003, 288, 4, 6, 68⟩,
  ⟨1003, 289, 4, 6, 88⟩,
  ⟨1003, 290, 4, 6, 88⟩,
  ⟨1003, 296, 4, 6, 86⟩,
  ⟨1003, 297, 3, 6, 100⟩,
  ⟨1003, 298, 3, 6, 100⟩,
  ⟨1003, 320, 4, 6, 68⟩,
  ⟨1003, 321, 4, 6, 88⟩,
  ⟨1003, 322, 4, 6, 88⟩,
  ⟨1003, 328, 4, 6, 86⟩,
  ⟨1003, 329, 3, 6, 100⟩,
  ⟨1003, 330, 3, 6, 100⟩,
  ⟨1003, 352, 3, 8, 83⟩,
  ⟨1003, 353, 3, 8, 93⟩,
  ⟨1003, 354, 3, 8, 93⟩,
  ⟨1003, 360, 3, 8, 94⟩,
  ⟨1003, 384, 4, 6, 68⟩,
  ⟨1003, 385, 4, 6, 88⟩,
  ⟨1003, 386, 4, 6, 88⟩,
  ⟨1003, 392, 4, 6, 86⟩,
  ⟨1003, 393, 3, 6, 100⟩,
  ⟨1003, 394, 3, 6, 100⟩,
  ⟨1003, 416, 3, 8, 83⟩,
  ⟨1003, 417, 3, 8, 93⟩,
  ⟨1003, 418, 3, 8, 93⟩,
  ⟨1003, 424, 3, 8, 94⟩,
  ⟨1003, 448, 3, 8, 83⟩,
  ⟨1003, 449, 3, 8, 93⟩,
  ⟨1003, 450, 3, 8, 93⟩]

theorem erdos1011PriceS10A4L5Range1003J0Keys : erdos1011PriceS10A4L5Range1003J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1003J0Domain 1003 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1003J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1003J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1003J0 {R J : Nat}
    (hR : 1003 ≤ R ∧ R < 1004) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 456)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1003J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1003J0Keys erdos1011PriceS10A4L5Range1003J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1003J0
