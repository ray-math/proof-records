import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range503Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range503Table : List Erdos1011PriceWitness := [
  ⟨503, 1, 4, 4, 44⟩,
  ⟨503, 2, 4, 4, 44⟩,
  ⟨503, 4, 4, 2, 44⟩,
  ⟨503, 5, 4, 4, 70⟩,
  ⟨503, 16, 4, 2, 44⟩,
  ⟨503, 17, 4, 4, 70⟩,
  ⟨503, 18, 4, 4, 70⟩,
  ⟨503, 20, 4, 4, 70⟩,
  ⟨503, 21, 4, 6, 90⟩,
  ⟨503, 32, 4, 4, 44⟩,
  ⟨503, 33, 4, 6, 70⟩,
  ⟨503, 34, 4, 6, 70⟩,
  ⟨503, 36, 4, 4, 70⟩,
  ⟨503, 37, 4, 6, 90⟩,
  ⟨503, 64, 4, 4, 44⟩,
  ⟨503, 66, 4, 6, 70⟩,
  ⟨503, 68, 4, 4, 70⟩,
  ⟨503, 80, 4, 4, 70⟩,
  ⟨503, 82, 4, 6, 90⟩,
  ⟨503, 84, 4, 6, 90⟩,
  ⟨503, 128, 4, 4, 44⟩,
  ⟨503, 129, 4, 6, 70⟩,
  ⟨503, 130, 4, 6, 70⟩,
  ⟨503, 132, 4, 4, 70⟩,
  ⟨503, 133, 4, 6, 90⟩,
  ⟨503, 144, 4, 4, 70⟩,
  ⟨503, 145, 4, 6, 90⟩,
  ⟨503, 146, 4, 6, 90⟩,
  ⟨503, 148, 4, 6, 90⟩,
  ⟨503, 149, 4, 8, 104⟩,
  ⟨503, 160, 4, 6, 70⟩,
  ⟨503, 161, 4, 8, 90⟩,
  ⟨503, 162, 3, 8, 90⟩,
  ⟨503, 164, 4, 6, 90⟩,
  ⟨503, 165, 3, 8, 102⟩,
  ⟨503, 192, 4, 6, 70⟩,
  ⟨503, 194, 4, 8, 90⟩,
  ⟨503, 196, 4, 6, 90⟩,
  ⟨503, 208, 4, 6, 90⟩,
  ⟨503, 210, 3, 8, 102⟩,
  ⟨503, 212, 4, 8, 104⟩,
  ⟨503, 256, 4, 4, 44⟩,
  ⟨503, 257, 4, 6, 70⟩,
  ⟨503, 258, 4, 6, 70⟩,
  ⟨503, 260, 4, 4, 70⟩,
  ⟨503, 261, 4, 6, 90⟩,
  ⟨503, 272, 4, 4, 70⟩,
  ⟨503, 273, 4, 6, 90⟩,
  ⟨503, 274, 4, 6, 90⟩,
  ⟨503, 276, 4, 6, 90⟩,
  ⟨503, 277, 4, 8, 104⟩,
  ⟨503, 288, 4, 6, 70⟩,
  ⟨503, 289, 4, 8, 90⟩,
  ⟨503, 290, 3, 8, 90⟩,
  ⟨503, 292, 4, 6, 90⟩,
  ⟨503, 293, 3, 8, 102⟩,
  ⟨503, 320, 4, 6, 70⟩,
  ⟨503, 322, 4, 8, 90⟩,
  ⟨503, 324, 4, 6, 90⟩,
  ⟨503, 336, 4, 6, 90⟩,
  ⟨503, 338, 3, 8, 102⟩,
  ⟨503, 340, 4, 8, 104⟩,
  ⟨503, 384, 4, 6, 70⟩,
  ⟨503, 385, 3, 8, 90⟩,
  ⟨503, 386, 3, 8, 88⟩,
  ⟨503, 388, 4, 6, 90⟩,
  ⟨503, 389, 3, 8, 100⟩,
  ⟨503, 400, 4, 6, 90⟩,
  ⟨503, 401, 3, 8, 100⟩,
  ⟨503, 402, 3, 8, 98⟩,
  ⟨503, 404, 4, 8, 104⟩,
  ⟨503, 416, 3, 8, 88⟩,
  ⟨503, 417, 3, 8, 94⟩,
  ⟨503, 418, 3, 8, 92⟩,
  ⟨503, 420, 3, 8, 98⟩,
  ⟨503, 448, 3, 8, 90⟩,
  ⟨503, 450, 3, 8, 94⟩,
  ⟨503, 452, 3, 8, 100⟩,
  ⟨503, 464, 3, 8, 100⟩]

theorem erdos1011PriceS10A4L7Range503Keys : erdos1011PriceS10A4L7Range503Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range503Domain 503 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range503Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range503Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range503 {R J : Nat}
    (hR : 503 ≤ R ∧ R < 504) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range503Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range503Keys erdos1011PriceS10A4L7Range503Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range503
