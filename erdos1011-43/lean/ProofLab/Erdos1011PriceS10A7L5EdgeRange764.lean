import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange764Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange764Table : List Erdos1011PriceWitness := [
  ⟨764, 4, 6, 4, 42⟩,
  ⟨764, 8, 6, 6, 42⟩,
  ⟨764, 16, 6, 4, 42⟩,
  ⟨764, 20, 4, 6, 72⟩,
  ⟨764, 32, 6, 6, 42⟩,
  ⟨764, 36, 4, 6, 72⟩,
  ⟨764, 40, 4, 6, 72⟩,
  ⟨764, 48, 4, 6, 72⟩,
  ⟨764, 52, 4, 6, 88⟩,
  ⟨764, 64, 6, 6, 42⟩,
  ⟨764, 68, 4, 6, 72⟩,
  ⟨764, 72, 4, 6, 72⟩,
  ⟨764, 80, 4, 6, 72⟩,
  ⟨764, 84, 4, 6, 88⟩,
  ⟨764, 96, 4, 6, 72⟩,
  ⟨764, 100, 4, 8, 88⟩,
  ⟨764, 104, 4, 8, 88⟩,
  ⟨764, 112, 4, 8, 88⟩,
  ⟨764, 116, 4, 8, 98⟩,
  ⟨764, 128, 6, 6, 42⟩,
  ⟨764, 132, 4, 6, 72⟩,
  ⟨764, 136, 4, 6, 72⟩,
  ⟨764, 144, 4, 6, 72⟩,
  ⟨764, 148, 4, 6, 88⟩,
  ⟨764, 160, 4, 6, 72⟩,
  ⟨764, 164, 4, 8, 88⟩,
  ⟨764, 168, 4, 8, 88⟩,
  ⟨764, 176, 4, 8, 88⟩,
  ⟨764, 180, 4, 8, 98⟩,
  ⟨764, 192, 4, 6, 72⟩,
  ⟨764, 196, 4, 8, 88⟩,
  ⟨764, 200, 4, 8, 88⟩,
  ⟨764, 208, 4, 8, 88⟩,
  ⟨764, 212, 4, 8, 98⟩,
  ⟨764, 224, 4, 8, 88⟩,
  ⟨764, 228, 4, 10, 100⟩,
  ⟨764, 232, 4, 10, 100⟩,
  ⟨764, 240, 4, 10, 100⟩,
  ⟨764, 244, 4, 10, 104⟩,
  ⟨764, 512, 6, 6, 42⟩,
  ⟨764, 516, 4, 6, 72⟩,
  ⟨764, 520, 4, 6, 72⟩,
  ⟨764, 528, 4, 6, 72⟩,
  ⟨764, 532, 4, 6, 88⟩,
  ⟨764, 544, 4, 6, 72⟩,
  ⟨764, 548, 4, 8, 88⟩,
  ⟨764, 552, 4, 8, 88⟩,
  ⟨764, 560, 4, 8, 88⟩,
  ⟨764, 564, 4, 8, 98⟩,
  ⟨764, 576, 4, 6, 72⟩,
  ⟨764, 580, 4, 8, 88⟩,
  ⟨764, 584, 4, 8, 88⟩,
  ⟨764, 592, 4, 8, 88⟩,
  ⟨764, 596, 4, 8, 98⟩,
  ⟨764, 608, 4, 8, 88⟩,
  ⟨764, 612, 4, 10, 100⟩,
  ⟨764, 616, 4, 10, 100⟩,
  ⟨764, 624, 4, 10, 100⟩,
  ⟨764, 628, 4, 10, 104⟩,
  ⟨764, 640, 4, 6, 72⟩,
  ⟨764, 644, 4, 8, 88⟩,
  ⟨764, 648, 4, 8, 88⟩,
  ⟨764, 656, 4, 8, 88⟩,
  ⟨764, 660, 4, 8, 98⟩,
  ⟨764, 672, 4, 8, 88⟩,
  ⟨764, 676, 4, 10, 100⟩,
  ⟨764, 680, 4, 10, 100⟩,
  ⟨764, 688, 4, 10, 100⟩,
  ⟨764, 692, 4, 10, 104⟩,
  ⟨764, 704, 4, 8, 88⟩,
  ⟨764, 708, 4, 10, 100⟩,
  ⟨764, 712, 4, 10, 100⟩,
  ⟨764, 720, 4, 10, 100⟩,
  ⟨764, 724, 4, 10, 104⟩,
  ⟨764, 736, 4, 10, 100⟩,
  ⟨764, 740, 2, 12, 104⟩,
  ⟨764, 744, 2, 12, 102⟩,
  ⟨764, 752, 2, 12, 104⟩,
  ⟨764, 756, 2, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange764Keys : erdos1011PriceS10A7L5EdgeRange764Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange764Domain 764 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange764Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange764Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange764 {R J : Nat}
    (hR : 764 ≤ R ∧ R < 765) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange764Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange764Keys erdos1011PriceS10A7L5EdgeRange764Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange764
