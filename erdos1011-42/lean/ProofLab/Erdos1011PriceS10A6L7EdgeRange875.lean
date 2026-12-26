import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange875Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange875Table : List Erdos1011PriceWitness := [
  ⟨875, 1, 6, 6, 50⟩,
  ⟨875, 2, 6, 4, 50⟩,
  ⟨875, 8, 6, 2, 48⟩,
  ⟨875, 9, 6, 6, 80⟩,
  ⟨875, 10, 6, 4, 80⟩,
  ⟨875, 32, 6, 4, 50⟩,
  ⟨875, 33, 6, 6, 82⟩,
  ⟨875, 34, 6, 6, 80⟩,
  ⟨875, 40, 6, 4, 80⟩,
  ⟨875, 41, 6, 6, 102⟩,
  ⟨875, 42, 6, 6, 100⟩,
  ⟨875, 64, 6, 6, 50⟩,
  ⟨875, 66, 6, 6, 82⟩,
  ⟨875, 72, 6, 6, 80⟩,
  ⟨875, 74, 6, 6, 102⟩,
  ⟨875, 256, 6, 6, 50⟩,
  ⟨875, 257, 5, 8, 82⟩,
  ⟨875, 258, 6, 6, 82⟩,
  ⟨875, 264, 6, 6, 80⟩,
  ⟨875, 265, 4, 8, 100⟩,
  ⟨875, 266, 6, 6, 102⟩,
  ⟨875, 288, 6, 6, 82⟩,
  ⟨875, 289, 4, 8, 100⟩,
  ⟨875, 290, 5, 8, 102⟩,
  ⟨875, 296, 6, 6, 102⟩,
  ⟨875, 297, 4, 8, 110⟩,
  ⟨875, 298, 5, 8, 112⟩,
  ⟨875, 320, 5, 8, 82⟩,
  ⟨875, 322, 4, 8, 100⟩,
  ⟨875, 328, 4, 8, 100⟩,
  ⟨875, 330, 4, 8, 110⟩,
  ⟨875, 512, 6, 6, 50⟩,
  ⟨875, 513, 5, 8, 82⟩,
  ⟨875, 514, 6, 6, 82⟩,
  ⟨875, 520, 6, 6, 80⟩,
  ⟨875, 521, 4, 8, 100⟩,
  ⟨875, 522, 6, 6, 102⟩,
  ⟨875, 544, 6, 6, 82⟩,
  ⟨875, 545, 4, 8, 100⟩,
  ⟨875, 546, 5, 8, 102⟩,
  ⟨875, 552, 6, 6, 102⟩,
  ⟨875, 553, 4, 8, 110⟩,
  ⟨875, 554, 5, 8, 112⟩,
  ⟨875, 576, 5, 8, 82⟩,
  ⟨875, 578, 4, 8, 100⟩,
  ⟨875, 584, 4, 8, 100⟩,
  ⟨875, 586, 4, 8, 110⟩,
  ⟨875, 768, 4, 8, 82⟩,
  ⟨875, 769, 4, 10, 94⟩,
  ⟨875, 770, 4, 8, 98⟩,
  ⟨875, 776, 4, 8, 98⟩,
  ⟨875, 777, 4, 10, 104⟩,
  ⟨875, 778, 4, 8, 108⟩,
  ⟨875, 800, 4, 8, 98⟩,
  ⟨875, 801, 4, 10, 104⟩,
  ⟨875, 802, 4, 8, 108⟩,
  ⟨875, 808, 4, 8, 108⟩,
  ⟨875, 809, 4, 10, 108⟩,
  ⟨875, 810, 4, 10, 112⟩,
  ⟨875, 832, 4, 10, 94⟩,
  ⟨875, 834, 4, 10, 104⟩,
  ⟨875, 840, 4, 10, 104⟩,
  ⟨875, 842, 4, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange875Keys : erdos1011PriceS10A6L7EdgeRange875Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange875Domain 875 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange875Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange875Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange875 {R J : Nat}
    (hR : 875 ≤ R ∧ R < 876) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange875Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange875Keys erdos1011PriceS10A6L7EdgeRange875Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange875
