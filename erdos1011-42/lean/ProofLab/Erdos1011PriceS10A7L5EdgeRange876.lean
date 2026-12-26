import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange876Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange876Table : List Erdos1011PriceWitness := [
  ⟨876, 4, 6, 6, 44⟩,
  ⟨876, 8, 6, 6, 44⟩,
  ⟨876, 32, 6, 6, 44⟩,
  ⟨876, 36, 6, 8, 70⟩,
  ⟨876, 40, 6, 8, 70⟩,
  ⟨876, 64, 6, 6, 44⟩,
  ⟨876, 68, 6, 8, 70⟩,
  ⟨876, 72, 6, 8, 70⟩,
  ⟨876, 96, 6, 8, 70⟩,
  ⟨876, 100, 6, 8, 88⟩,
  ⟨876, 104, 6, 8, 88⟩,
  ⟨876, 256, 6, 6, 44⟩,
  ⟨876, 260, 6, 8, 70⟩,
  ⟨876, 264, 6, 8, 70⟩,
  ⟨876, 288, 6, 8, 70⟩,
  ⟨876, 292, 6, 8, 88⟩,
  ⟨876, 296, 6, 8, 88⟩,
  ⟨876, 320, 6, 8, 70⟩,
  ⟨876, 324, 6, 8, 88⟩,
  ⟨876, 328, 6, 8, 88⟩,
  ⟨876, 352, 4, 10, 88⟩,
  ⟨876, 356, 4, 10, 94⟩,
  ⟨876, 360, 4, 10, 94⟩,
  ⟨876, 512, 6, 6, 44⟩,
  ⟨876, 516, 6, 8, 70⟩,
  ⟨876, 520, 6, 8, 70⟩,
  ⟨876, 544, 6, 8, 70⟩,
  ⟨876, 548, 6, 8, 88⟩,
  ⟨876, 552, 6, 8, 88⟩,
  ⟨876, 576, 6, 8, 70⟩,
  ⟨876, 580, 6, 8, 88⟩,
  ⟨876, 584, 6, 8, 88⟩,
  ⟨876, 608, 4, 10, 88⟩,
  ⟨876, 612, 4, 10, 94⟩,
  ⟨876, 616, 4, 10, 94⟩,
  ⟨876, 768, 6, 8, 70⟩,
  ⟨876, 772, 6, 8, 88⟩,
  ⟨876, 776, 6, 8, 88⟩,
  ⟨876, 800, 4, 10, 88⟩,
  ⟨876, 804, 4, 10, 94⟩,
  ⟨876, 808, 4, 10, 94⟩,
  ⟨876, 832, 4, 10, 88⟩,
  ⟨876, 836, 4, 10, 94⟩,
  ⟨876, 840, 4, 10, 94⟩,
  ⟨876, 864, 4, 12, 90⟩,
  ⟨876, 868, 2, 12, 90⟩,
  ⟨876, 872, 2, 12, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange876Keys : erdos1011PriceS10A7L5EdgeRange876Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange876Domain 876 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange876Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange876Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange876 {R J : Nat}
    (hR : 876 ≤ R ∧ R < 877) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange876Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange876Keys erdos1011PriceS10A7L5EdgeRange876Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange876
