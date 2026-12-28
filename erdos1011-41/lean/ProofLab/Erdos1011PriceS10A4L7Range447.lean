import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range447Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range447Table : List Erdos1011PriceWitness := [
  ⟨447, 1, 4, 2, 44⟩,
  ⟨447, 2, 4, 4, 44⟩,
  ⟨447, 4, 4, 4, 44⟩,
  ⟨447, 5, 4, 4, 70⟩,
  ⟨447, 8, 4, 4, 44⟩,
  ⟨447, 9, 4, 4, 70⟩,
  ⟨447, 10, 4, 6, 70⟩,
  ⟨447, 16, 4, 4, 44⟩,
  ⟨447, 17, 4, 4, 70⟩,
  ⟨447, 18, 4, 6, 70⟩,
  ⟨447, 20, 4, 6, 70⟩,
  ⟨447, 21, 4, 6, 90⟩,
  ⟨447, 32, 4, 2, 44⟩,
  ⟨447, 33, 4, 4, 70⟩,
  ⟨447, 34, 4, 4, 70⟩,
  ⟨447, 36, 4, 4, 70⟩,
  ⟨447, 37, 4, 6, 90⟩,
  ⟨447, 40, 4, 4, 70⟩,
  ⟨447, 41, 4, 6, 90⟩,
  ⟨447, 42, 4, 6, 90⟩,
  ⟨447, 128, 4, 4, 44⟩,
  ⟨447, 129, 4, 4, 70⟩,
  ⟨447, 130, 4, 6, 70⟩,
  ⟨447, 132, 4, 6, 70⟩,
  ⟨447, 133, 4, 6, 90⟩,
  ⟨447, 136, 4, 6, 70⟩,
  ⟨447, 137, 4, 6, 90⟩,
  ⟨447, 138, 4, 8, 90⟩,
  ⟨447, 144, 4, 6, 70⟩,
  ⟨447, 145, 4, 6, 90⟩,
  ⟨447, 146, 3, 8, 90⟩,
  ⟨447, 148, 4, 8, 90⟩,
  ⟨447, 149, 3, 8, 102⟩,
  ⟨447, 160, 4, 4, 70⟩,
  ⟨447, 161, 4, 6, 90⟩,
  ⟨447, 162, 4, 6, 90⟩,
  ⟨447, 164, 4, 6, 90⟩,
  ⟨447, 165, 4, 8, 104⟩,
  ⟨447, 168, 4, 6, 90⟩,
  ⟨447, 169, 4, 8, 104⟩,
  ⟨447, 170, 3, 8, 102⟩,
  ⟨447, 256, 4, 4, 44⟩,
  ⟨447, 257, 4, 4, 70⟩,
  ⟨447, 258, 4, 6, 70⟩,
  ⟨447, 260, 4, 6, 70⟩,
  ⟨447, 261, 4, 6, 90⟩,
  ⟨447, 264, 4, 6, 70⟩,
  ⟨447, 265, 4, 6, 90⟩,
  ⟨447, 266, 4, 8, 90⟩,
  ⟨447, 272, 4, 6, 70⟩,
  ⟨447, 273, 4, 6, 90⟩,
  ⟨447, 274, 3, 8, 90⟩,
  ⟨447, 276, 4, 8, 90⟩,
  ⟨447, 277, 3, 8, 102⟩,
  ⟨447, 288, 4, 4, 70⟩,
  ⟨447, 289, 4, 6, 90⟩,
  ⟨447, 290, 4, 6, 90⟩,
  ⟨447, 292, 4, 6, 90⟩,
  ⟨447, 293, 4, 8, 104⟩,
  ⟨447, 296, 4, 6, 90⟩,
  ⟨447, 297, 4, 8, 104⟩,
  ⟨447, 298, 3, 8, 102⟩,
  ⟨447, 384, 4, 6, 70⟩,
  ⟨447, 385, 4, 6, 90⟩,
  ⟨447, 386, 3, 8, 88⟩,
  ⟨447, 388, 3, 8, 90⟩,
  ⟨447, 389, 3, 8, 100⟩,
  ⟨447, 392, 3, 8, 90⟩,
  ⟨447, 393, 3, 8, 100⟩,
  ⟨447, 394, 3, 8, 94⟩,
  ⟨447, 400, 3, 8, 88⟩,
  ⟨447, 401, 3, 8, 98⟩,
  ⟨447, 402, 3, 8, 92⟩,
  ⟨447, 404, 3, 8, 94⟩,
  ⟨447, 416, 4, 6, 90⟩,
  ⟨447, 417, 4, 8, 104⟩,
  ⟨447, 418, 3, 8, 98⟩,
  ⟨447, 420, 3, 8, 100⟩,
  ⟨447, 424, 3, 8, 100⟩]

theorem erdos1011PriceS10A4L7Range447Keys : erdos1011PriceS10A4L7Range447Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range447Domain 447 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range447Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range447Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range447 {R J : Nat}
    (hR : 447 ≤ R ∧ R < 448) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range447Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range447Keys erdos1011PriceS10A4L7Range447Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range447
