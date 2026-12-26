import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange815Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange815Table : List Erdos1011PriceWitness := [
  ⟨815, 1, 6, 4, 50⟩,
  ⟨815, 2, 6, 6, 50⟩,
  ⟨815, 4, 6, 6, 50⟩,
  ⟨815, 5, 6, 6, 82⟩,
  ⟨815, 8, 6, 4, 50⟩,
  ⟨815, 9, 6, 6, 80⟩,
  ⟨815, 10, 6, 6, 82⟩,
  ⟨815, 32, 6, 2, 48⟩,
  ⟨815, 33, 6, 4, 80⟩,
  ⟨815, 34, 6, 6, 80⟩,
  ⟨815, 36, 6, 6, 80⟩,
  ⟨815, 37, 6, 6, 102⟩,
  ⟨815, 40, 6, 4, 80⟩,
  ⟨815, 41, 6, 6, 100⟩,
  ⟨815, 42, 6, 6, 102⟩,
  ⟨815, 256, 6, 6, 50⟩,
  ⟨815, 257, 6, 6, 82⟩,
  ⟨815, 258, 5, 8, 82⟩,
  ⟨815, 260, 5, 8, 82⟩,
  ⟨815, 261, 4, 8, 100⟩,
  ⟨815, 264, 6, 6, 82⟩,
  ⟨815, 265, 5, 8, 102⟩,
  ⟨815, 266, 4, 8, 100⟩,
  ⟨815, 288, 6, 6, 80⟩,
  ⟨815, 289, 6, 6, 102⟩,
  ⟨815, 290, 4, 8, 100⟩,
  ⟨815, 292, 4, 8, 100⟩,
  ⟨815, 293, 4, 8, 110⟩,
  ⟨815, 296, 6, 6, 102⟩,
  ⟨815, 297, 5, 8, 112⟩,
  ⟨815, 298, 4, 8, 110⟩,
  ⟨815, 512, 6, 6, 50⟩,
  ⟨815, 513, 6, 6, 82⟩,
  ⟨815, 514, 5, 8, 82⟩,
  ⟨815, 516, 5, 8, 82⟩,
  ⟨815, 517, 4, 8, 100⟩,
  ⟨815, 520, 6, 6, 82⟩,
  ⟨815, 521, 5, 8, 102⟩,
  ⟨815, 522, 4, 8, 100⟩,
  ⟨815, 544, 6, 6, 80⟩,
  ⟨815, 545, 6, 6, 102⟩,
  ⟨815, 546, 4, 8, 100⟩,
  ⟨815, 548, 4, 8, 100⟩,
  ⟨815, 549, 4, 8, 110⟩,
  ⟨815, 552, 6, 6, 102⟩,
  ⟨815, 553, 5, 8, 112⟩,
  ⟨815, 554, 4, 8, 110⟩,
  ⟨815, 768, 4, 8, 82⟩,
  ⟨815, 769, 4, 8, 98⟩,
  ⟨815, 770, 4, 10, 94⟩,
  ⟨815, 772, 4, 10, 94⟩,
  ⟨815, 773, 4, 10, 104⟩,
  ⟨815, 776, 4, 8, 98⟩,
  ⟨815, 777, 4, 8, 108⟩,
  ⟨815, 778, 4, 10, 104⟩,
  ⟨815, 800, 4, 8, 98⟩,
  ⟨815, 801, 4, 8, 108⟩,
  ⟨815, 802, 4, 10, 104⟩,
  ⟨815, 804, 4, 10, 104⟩,
  ⟨815, 805, 4, 10, 108⟩,
  ⟨815, 808, 4, 8, 108⟩,
  ⟨815, 809, 4, 10, 112⟩,
  ⟨815, 810, 4, 10, 108⟩,
  ⟨816, 16, 8, 8, 36⟩,
  ⟨816, 32, 8, 8, 36⟩,
  ⟨816, 256, 8, 8, 36⟩,
  ⟨816, 272, 8, 10, 54⟩,
  ⟨816, 288, 8, 10, 54⟩,
  ⟨816, 512, 8, 8, 36⟩,
  ⟨816, 528, 8, 10, 54⟩,
  ⟨816, 544, 8, 10, 54⟩,
  ⟨816, 768, 8, 10, 54⟩,
  ⟨816, 784, 6, 12, 60⟩,
  ⟨816, 800, 6, 12, 60⟩]

theorem erdos1011PriceS10A6L7EdgeRange815Keys : erdos1011PriceS10A6L7EdgeRange815Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange815Domain 815 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange815Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange815Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange815 {R J : Nat}
    (hR : 815 ≤ R ∧ R < 817) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange815Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange815Keys erdos1011PriceS10A6L7EdgeRange815Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange815
