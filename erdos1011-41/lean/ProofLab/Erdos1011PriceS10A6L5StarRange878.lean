import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange878Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange878Table : List Erdos1011PriceWitness := [
  ⟨878, 2, 6, 4, 42⟩,
  ⟨878, 4, 6, 6, 42⟩,
  ⟨878, 8, 6, 4, 42⟩,
  ⟨878, 10, 4, 6, 72⟩,
  ⟨878, 32, 6, 6, 42⟩,
  ⟨878, 34, 4, 6, 72⟩,
  ⟨878, 36, 4, 6, 72⟩,
  ⟨878, 40, 4, 6, 72⟩,
  ⟨878, 42, 4, 6, 88⟩,
  ⟨878, 64, 6, 6, 42⟩,
  ⟨878, 66, 4, 6, 72⟩,
  ⟨878, 68, 4, 6, 72⟩,
  ⟨878, 72, 4, 6, 72⟩,
  ⟨878, 74, 4, 6, 88⟩,
  ⟨878, 96, 4, 6, 72⟩,
  ⟨878, 98, 4, 8, 88⟩,
  ⟨878, 100, 4, 8, 88⟩,
  ⟨878, 104, 4, 8, 88⟩,
  ⟨878, 106, 4, 8, 98⟩,
  ⟨878, 256, 6, 6, 42⟩,
  ⟨878, 258, 4, 6, 72⟩,
  ⟨878, 260, 4, 6, 72⟩,
  ⟨878, 264, 4, 6, 72⟩,
  ⟨878, 266, 4, 6, 88⟩,
  ⟨878, 288, 4, 6, 72⟩,
  ⟨878, 290, 4, 8, 88⟩,
  ⟨878, 292, 4, 8, 88⟩,
  ⟨878, 296, 4, 8, 88⟩,
  ⟨878, 298, 4, 8, 98⟩,
  ⟨878, 320, 4, 6, 72⟩,
  ⟨878, 322, 4, 8, 88⟩,
  ⟨878, 324, 4, 8, 88⟩,
  ⟨878, 328, 4, 8, 88⟩,
  ⟨878, 330, 4, 8, 98⟩,
  ⟨878, 352, 4, 8, 88⟩,
  ⟨878, 354, 4, 10, 100⟩,
  ⟨878, 356, 4, 10, 100⟩,
  ⟨878, 360, 4, 10, 100⟩,
  ⟨878, 362, 4, 10, 104⟩,
  ⟨878, 512, 6, 6, 42⟩,
  ⟨878, 514, 4, 6, 72⟩,
  ⟨878, 516, 4, 6, 72⟩,
  ⟨878, 520, 4, 6, 72⟩,
  ⟨878, 522, 4, 6, 88⟩,
  ⟨878, 544, 4, 6, 72⟩,
  ⟨878, 546, 4, 8, 88⟩,
  ⟨878, 548, 4, 8, 88⟩,
  ⟨878, 552, 4, 8, 88⟩,
  ⟨878, 554, 4, 8, 98⟩,
  ⟨878, 576, 4, 6, 72⟩,
  ⟨878, 578, 4, 8, 88⟩,
  ⟨878, 580, 4, 8, 88⟩,
  ⟨878, 584, 4, 8, 88⟩,
  ⟨878, 586, 4, 8, 98⟩,
  ⟨878, 608, 4, 8, 88⟩,
  ⟨878, 610, 4, 10, 100⟩,
  ⟨878, 612, 4, 10, 100⟩,
  ⟨878, 616, 4, 10, 100⟩,
  ⟨878, 618, 4, 10, 104⟩,
  ⟨878, 768, 4, 6, 72⟩,
  ⟨878, 770, 4, 8, 88⟩,
  ⟨878, 772, 4, 8, 88⟩,
  ⟨878, 776, 4, 8, 88⟩,
  ⟨878, 778, 4, 8, 98⟩,
  ⟨878, 800, 4, 8, 88⟩,
  ⟨878, 802, 4, 10, 100⟩,
  ⟨878, 804, 4, 10, 100⟩,
  ⟨878, 808, 4, 10, 100⟩,
  ⟨878, 810, 4, 10, 104⟩,
  ⟨878, 832, 4, 8, 88⟩,
  ⟨878, 834, 4, 10, 100⟩,
  ⟨878, 836, 4, 10, 100⟩,
  ⟨878, 840, 4, 10, 100⟩,
  ⟨878, 842, 4, 10, 104⟩,
  ⟨878, 864, 3, 10, 99⟩,
  ⟨878, 866, 0, 12, 102⟩,
  ⟨878, 868, 2, 12, 98⟩,
  ⟨878, 872, 0, 12, 102⟩,
  ⟨878, 874, 0, 12, 98⟩]

theorem erdos1011PriceS10A6L5StarRange878Keys : erdos1011PriceS10A6L5StarRange878Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange878Domain 878 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange878Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange878Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange878 {R J : Nat}
    (hR : 878 ≤ R ∧ R < 879) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange878Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange878Keys erdos1011PriceS10A6L5StarRange878Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange878
