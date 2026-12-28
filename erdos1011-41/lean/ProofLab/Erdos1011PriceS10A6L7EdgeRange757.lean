import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange757Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange757Table : List Erdos1011PriceWitness := [
  ⟨757, 1, 6, 4, 50⟩,
  ⟨757, 4, 6, 2, 48⟩,
  ⟨757, 5, 6, 4, 80⟩,
  ⟨757, 16, 6, 4, 50⟩,
  ⟨757, 17, 6, 6, 80⟩,
  ⟨757, 20, 6, 4, 80⟩,
  ⟨757, 21, 6, 6, 100⟩,
  ⟨757, 32, 6, 6, 50⟩,
  ⟨757, 33, 6, 6, 82⟩,
  ⟨757, 36, 6, 6, 80⟩,
  ⟨757, 37, 6, 6, 102⟩,
  ⟨757, 64, 6, 6, 50⟩,
  ⟨757, 68, 6, 6, 80⟩,
  ⟨757, 80, 6, 6, 82⟩,
  ⟨757, 84, 6, 6, 102⟩,
  ⟨757, 128, 6, 6, 50⟩,
  ⟨757, 129, 6, 6, 82⟩,
  ⟨757, 132, 6, 6, 80⟩,
  ⟨757, 133, 6, 6, 102⟩,
  ⟨757, 144, 6, 6, 82⟩,
  ⟨757, 145, 5, 8, 102⟩,
  ⟨757, 148, 6, 6, 102⟩,
  ⟨757, 149, 5, 8, 112⟩,
  ⟨757, 160, 5, 8, 82⟩,
  ⟨757, 161, 4, 8, 100⟩,
  ⟨757, 164, 4, 8, 100⟩,
  ⟨757, 165, 4, 8, 110⟩,
  ⟨757, 192, 5, 8, 82⟩,
  ⟨757, 196, 4, 8, 100⟩,
  ⟨757, 208, 4, 8, 100⟩,
  ⟨757, 212, 4, 8, 110⟩,
  ⟨757, 512, 6, 6, 50⟩,
  ⟨757, 513, 6, 6, 82⟩,
  ⟨757, 516, 6, 6, 80⟩,
  ⟨757, 517, 6, 6, 102⟩,
  ⟨757, 528, 6, 6, 82⟩,
  ⟨757, 529, 5, 8, 102⟩,
  ⟨757, 532, 6, 6, 102⟩,
  ⟨757, 533, 5, 8, 112⟩,
  ⟨757, 544, 5, 8, 82⟩,
  ⟨757, 545, 4, 8, 100⟩,
  ⟨757, 548, 4, 8, 100⟩,
  ⟨757, 549, 4, 8, 110⟩,
  ⟨757, 576, 5, 8, 82⟩,
  ⟨757, 580, 4, 8, 100⟩,
  ⟨757, 592, 4, 8, 100⟩,
  ⟨757, 596, 4, 8, 110⟩,
  ⟨757, 640, 4, 8, 82⟩,
  ⟨757, 641, 4, 8, 98⟩,
  ⟨757, 644, 4, 8, 98⟩,
  ⟨757, 645, 4, 8, 108⟩,
  ⟨757, 656, 4, 8, 98⟩,
  ⟨757, 657, 4, 8, 108⟩,
  ⟨757, 660, 4, 8, 108⟩,
  ⟨757, 661, 4, 10, 112⟩,
  ⟨757, 672, 4, 10, 94⟩,
  ⟨757, 673, 4, 10, 104⟩,
  ⟨757, 676, 4, 10, 104⟩,
  ⟨757, 677, 4, 10, 108⟩,
  ⟨757, 704, 4, 10, 94⟩,
  ⟨757, 708, 4, 10, 104⟩,
  ⟨757, 720, 4, 10, 104⟩,
  ⟨757, 724, 4, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange757Keys : erdos1011PriceS10A6L7EdgeRange757Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange757Domain 757 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange757Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange757Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange757 {R J : Nat}
    (hR : 757 ≤ R ∧ R < 758) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange757Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange757Keys erdos1011PriceS10A6L7EdgeRange757Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange757
