import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range509Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range509Table : List Erdos1011PriceWitness := [
  ⟨509, 1, 4, 2, 44⟩,
  ⟨509, 4, 4, 2, 44⟩,
  ⟨509, 5, 4, 4, 70⟩,
  ⟨509, 8, 4, 4, 44⟩,
  ⟨509, 9, 4, 4, 70⟩,
  ⟨509, 16, 4, 4, 44⟩,
  ⟨509, 17, 4, 4, 70⟩,
  ⟨509, 20, 4, 4, 70⟩,
  ⟨509, 21, 4, 6, 90⟩,
  ⟨509, 32, 4, 4, 44⟩,
  ⟨509, 33, 4, 4, 70⟩,
  ⟨509, 36, 4, 4, 70⟩,
  ⟨509, 37, 4, 6, 90⟩,
  ⟨509, 40, 4, 6, 70⟩,
  ⟨509, 41, 4, 6, 90⟩,
  ⟨509, 64, 4, 4, 44⟩,
  ⟨509, 68, 4, 4, 70⟩,
  ⟨509, 72, 4, 6, 70⟩,
  ⟨509, 80, 4, 6, 70⟩,
  ⟨509, 84, 4, 6, 90⟩,
  ⟨509, 128, 4, 4, 44⟩,
  ⟨509, 129, 4, 4, 70⟩,
  ⟨509, 132, 4, 4, 70⟩,
  ⟨509, 133, 4, 6, 90⟩,
  ⟨509, 136, 4, 6, 70⟩,
  ⟨509, 137, 4, 6, 90⟩,
  ⟨509, 144, 4, 6, 70⟩,
  ⟨509, 145, 4, 6, 90⟩,
  ⟨509, 148, 4, 6, 90⟩,
  ⟨509, 149, 4, 8, 104⟩,
  ⟨509, 160, 4, 6, 70⟩,
  ⟨509, 161, 4, 6, 90⟩,
  ⟨509, 164, 4, 6, 90⟩,
  ⟨509, 165, 4, 8, 104⟩,
  ⟨509, 168, 4, 8, 90⟩,
  ⟨509, 169, 3, 8, 102⟩,
  ⟨509, 192, 4, 6, 70⟩,
  ⟨509, 196, 4, 6, 90⟩,
  ⟨509, 200, 3, 8, 90⟩,
  ⟨509, 208, 4, 8, 90⟩,
  ⟨509, 212, 3, 8, 102⟩,
  ⟨509, 256, 4, 4, 44⟩,
  ⟨509, 257, 4, 4, 70⟩,
  ⟨509, 260, 4, 4, 70⟩,
  ⟨509, 261, 4, 6, 90⟩,
  ⟨509, 264, 4, 6, 70⟩,
  ⟨509, 265, 4, 6, 90⟩,
  ⟨509, 272, 4, 6, 70⟩,
  ⟨509, 273, 4, 6, 90⟩,
  ⟨509, 276, 4, 6, 90⟩,
  ⟨509, 277, 4, 8, 104⟩,
  ⟨509, 288, 4, 6, 70⟩,
  ⟨509, 289, 4, 6, 90⟩,
  ⟨509, 292, 4, 6, 90⟩,
  ⟨509, 293, 4, 8, 104⟩,
  ⟨509, 296, 4, 8, 90⟩,
  ⟨509, 297, 3, 8, 102⟩,
  ⟨509, 320, 4, 6, 70⟩,
  ⟨509, 324, 4, 6, 90⟩,
  ⟨509, 328, 3, 8, 90⟩,
  ⟨509, 336, 4, 8, 90⟩,
  ⟨509, 340, 3, 8, 102⟩,
  ⟨509, 384, 4, 6, 70⟩,
  ⟨509, 385, 4, 6, 90⟩,
  ⟨509, 388, 4, 6, 90⟩,
  ⟨509, 389, 4, 8, 104⟩,
  ⟨509, 392, 3, 8, 88⟩,
  ⟨509, 393, 3, 8, 98⟩,
  ⟨509, 400, 3, 8, 90⟩,
  ⟨509, 401, 3, 8, 100⟩,
  ⟨509, 404, 3, 8, 100⟩,
  ⟨509, 416, 3, 8, 90⟩,
  ⟨509, 417, 3, 8, 100⟩,
  ⟨509, 420, 3, 8, 100⟩,
  ⟨509, 424, 3, 8, 94⟩,
  ⟨509, 448, 3, 8, 88⟩,
  ⟨509, 452, 3, 8, 98⟩,
  ⟨509, 456, 3, 8, 92⟩,
  ⟨509, 464, 3, 8, 94⟩]

theorem erdos1011PriceS10A4L7Range509Keys : erdos1011PriceS10A4L7Range509Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range509Domain 509 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range509Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range509Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range509 {R J : Nat}
    (hR : 509 ≤ R ∧ R < 510) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range509Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range509Keys erdos1011PriceS10A4L7Range509Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range509
