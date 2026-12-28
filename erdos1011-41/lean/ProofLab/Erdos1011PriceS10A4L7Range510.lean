import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range510Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range510Table : List Erdos1011PriceWitness := [
  ⟨510, 2, 4, 2, 44⟩,
  ⟨510, 4, 4, 4, 44⟩,
  ⟨510, 8, 4, 4, 44⟩,
  ⟨510, 10, 4, 4, 70⟩,
  ⟨510, 16, 4, 4, 44⟩,
  ⟨510, 18, 4, 4, 70⟩,
  ⟨510, 20, 4, 6, 70⟩,
  ⟨510, 32, 4, 4, 44⟩,
  ⟨510, 34, 4, 4, 70⟩,
  ⟨510, 36, 4, 6, 70⟩,
  ⟨510, 40, 4, 6, 70⟩,
  ⟨510, 42, 4, 6, 90⟩,
  ⟨510, 64, 4, 2, 44⟩,
  ⟨510, 66, 4, 4, 70⟩,
  ⟨510, 68, 4, 4, 70⟩,
  ⟨510, 72, 4, 4, 70⟩,
  ⟨510, 74, 4, 6, 90⟩,
  ⟨510, 80, 4, 4, 70⟩,
  ⟨510, 82, 4, 6, 90⟩,
  ⟨510, 84, 4, 6, 90⟩,
  ⟨510, 128, 4, 4, 44⟩,
  ⟨510, 130, 4, 4, 70⟩,
  ⟨510, 132, 4, 6, 70⟩,
  ⟨510, 136, 4, 6, 70⟩,
  ⟨510, 138, 4, 6, 90⟩,
  ⟨510, 144, 4, 6, 70⟩,
  ⟨510, 146, 4, 6, 90⟩,
  ⟨510, 148, 4, 8, 90⟩,
  ⟨510, 160, 4, 6, 70⟩,
  ⟨510, 162, 4, 6, 90⟩,
  ⟨510, 164, 3, 8, 90⟩,
  ⟨510, 168, 4, 8, 90⟩,
  ⟨510, 170, 3, 8, 102⟩,
  ⟨510, 192, 4, 4, 70⟩,
  ⟨510, 194, 4, 6, 90⟩,
  ⟨510, 196, 4, 6, 90⟩,
  ⟨510, 200, 4, 6, 90⟩,
  ⟨510, 202, 4, 8, 104⟩,
  ⟨510, 208, 4, 6, 90⟩,
  ⟨510, 210, 4, 8, 104⟩,
  ⟨510, 212, 3, 8, 102⟩,
  ⟨510, 256, 4, 4, 44⟩,
  ⟨510, 258, 4, 4, 70⟩,
  ⟨510, 260, 4, 6, 70⟩,
  ⟨510, 264, 4, 6, 70⟩,
  ⟨510, 266, 4, 6, 90⟩,
  ⟨510, 272, 4, 6, 70⟩,
  ⟨510, 274, 4, 6, 90⟩,
  ⟨510, 276, 4, 8, 90⟩,
  ⟨510, 288, 4, 6, 70⟩,
  ⟨510, 290, 4, 6, 90⟩,
  ⟨510, 292, 3, 8, 90⟩,
  ⟨510, 296, 4, 8, 90⟩,
  ⟨510, 298, 3, 8, 102⟩,
  ⟨510, 320, 4, 4, 70⟩,
  ⟨510, 322, 4, 6, 90⟩,
  ⟨510, 324, 4, 6, 90⟩,
  ⟨510, 328, 4, 6, 90⟩,
  ⟨510, 330, 4, 8, 104⟩,
  ⟨510, 336, 4, 6, 90⟩,
  ⟨510, 338, 4, 8, 104⟩,
  ⟨510, 340, 3, 8, 102⟩,
  ⟨510, 384, 4, 6, 70⟩,
  ⟨510, 386, 4, 6, 90⟩,
  ⟨510, 388, 3, 8, 88⟩,
  ⟨510, 392, 3, 8, 90⟩,
  ⟨510, 394, 3, 8, 100⟩,
  ⟨510, 400, 3, 8, 90⟩,
  ⟨510, 402, 3, 8, 100⟩,
  ⟨510, 404, 3, 8, 94⟩,
  ⟨510, 416, 3, 8, 88⟩,
  ⟨510, 418, 3, 8, 98⟩,
  ⟨510, 420, 3, 8, 92⟩,
  ⟨510, 424, 3, 8, 94⟩,
  ⟨510, 448, 4, 6, 90⟩,
  ⟨510, 450, 4, 8, 104⟩,
  ⟨510, 452, 3, 8, 98⟩,
  ⟨510, 456, 3, 8, 100⟩,
  ⟨510, 464, 3, 8, 100⟩]

theorem erdos1011PriceS10A4L7Range510Keys : erdos1011PriceS10A4L7Range510Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range510Domain 510 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range510Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range510Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range510 {R J : Nat}
    (hR : 510 ≤ R ∧ R < 511) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range510Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range510Keys erdos1011PriceS10A4L7Range510Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range510
