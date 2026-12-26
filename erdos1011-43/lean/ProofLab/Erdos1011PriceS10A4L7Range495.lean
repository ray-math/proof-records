import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range495Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range495Table : List Erdos1011PriceWitness := [
  ⟨495, 1, 4, 4, 44⟩,
  ⟨495, 2, 4, 4, 44⟩,
  ⟨495, 4, 4, 4, 44⟩,
  ⟨495, 5, 4, 6, 70⟩,
  ⟨495, 8, 4, 2, 44⟩,
  ⟨495, 9, 4, 4, 70⟩,
  ⟨495, 10, 4, 4, 70⟩,
  ⟨495, 32, 4, 2, 44⟩,
  ⟨495, 33, 4, 4, 70⟩,
  ⟨495, 34, 4, 4, 70⟩,
  ⟨495, 36, 4, 4, 70⟩,
  ⟨495, 37, 4, 6, 90⟩,
  ⟨495, 40, 4, 4, 70⟩,
  ⟨495, 41, 4, 6, 90⟩,
  ⟨495, 42, 4, 6, 90⟩,
  ⟨495, 64, 4, 4, 44⟩,
  ⟨495, 66, 4, 6, 70⟩,
  ⟨495, 68, 4, 6, 70⟩,
  ⟨495, 72, 4, 4, 70⟩,
  ⟨495, 74, 4, 6, 90⟩,
  ⟨495, 128, 4, 4, 44⟩,
  ⟨495, 129, 4, 6, 70⟩,
  ⟨495, 130, 4, 6, 70⟩,
  ⟨495, 132, 4, 6, 70⟩,
  ⟨495, 133, 4, 8, 90⟩,
  ⟨495, 136, 4, 4, 70⟩,
  ⟨495, 137, 4, 6, 90⟩,
  ⟨495, 138, 4, 6, 90⟩,
  ⟨495, 160, 4, 4, 70⟩,
  ⟨495, 161, 4, 6, 90⟩,
  ⟨495, 162, 4, 6, 90⟩,
  ⟨495, 164, 4, 6, 90⟩,
  ⟨495, 165, 3, 8, 102⟩,
  ⟨495, 168, 4, 6, 90⟩,
  ⟨495, 169, 4, 8, 104⟩,
  ⟨495, 170, 4, 8, 104⟩,
  ⟨495, 192, 4, 6, 70⟩,
  ⟨495, 194, 4, 8, 90⟩,
  ⟨495, 196, 3, 8, 90⟩,
  ⟨495, 200, 4, 6, 90⟩,
  ⟨495, 202, 3, 8, 102⟩,
  ⟨495, 256, 4, 4, 44⟩,
  ⟨495, 257, 4, 6, 70⟩,
  ⟨495, 258, 4, 6, 70⟩,
  ⟨495, 260, 4, 6, 70⟩,
  ⟨495, 261, 4, 8, 90⟩,
  ⟨495, 264, 4, 4, 70⟩,
  ⟨495, 265, 4, 6, 90⟩,
  ⟨495, 266, 4, 6, 90⟩,
  ⟨495, 288, 4, 4, 70⟩,
  ⟨495, 289, 4, 6, 90⟩,
  ⟨495, 290, 4, 6, 90⟩,
  ⟨495, 292, 4, 6, 90⟩,
  ⟨495, 293, 3, 8, 102⟩,
  ⟨495, 296, 4, 6, 90⟩,
  ⟨495, 297, 4, 8, 104⟩,
  ⟨495, 298, 4, 8, 104⟩,
  ⟨495, 320, 4, 6, 70⟩,
  ⟨495, 322, 4, 8, 90⟩,
  ⟨495, 324, 3, 8, 90⟩,
  ⟨495, 328, 4, 6, 90⟩,
  ⟨495, 330, 3, 8, 102⟩,
  ⟨495, 384, 4, 6, 70⟩,
  ⟨495, 385, 3, 8, 90⟩,
  ⟨495, 386, 3, 8, 90⟩,
  ⟨495, 388, 3, 8, 88⟩,
  ⟨495, 389, 3, 8, 94⟩,
  ⟨495, 392, 4, 6, 90⟩,
  ⟨495, 393, 3, 8, 100⟩,
  ⟨495, 394, 3, 8, 100⟩,
  ⟨495, 416, 4, 6, 90⟩,
  ⟨495, 417, 3, 8, 100⟩,
  ⟨495, 418, 3, 8, 100⟩,
  ⟨495, 420, 3, 8, 98⟩,
  ⟨495, 424, 4, 8, 104⟩,
  ⟨495, 448, 3, 8, 88⟩,
  ⟨495, 450, 3, 8, 94⟩,
  ⟨495, 452, 3, 8, 92⟩,
  ⟨495, 456, 3, 8, 98⟩]

theorem erdos1011PriceS10A4L7Range495Keys : erdos1011PriceS10A4L7Range495Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range495Domain 495 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range495Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range495Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range495 {R J : Nat}
    (hR : 495 ≤ R ∧ R < 496) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range495Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range495Keys erdos1011PriceS10A4L7Range495Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range495
