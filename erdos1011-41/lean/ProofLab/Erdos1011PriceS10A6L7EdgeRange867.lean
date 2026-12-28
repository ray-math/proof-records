import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange867Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange867Table : List Erdos1011PriceWitness := [
  ⟨867, 1, 6, 6, 44⟩,
  ⟨867, 2, 6, 6, 44⟩,
  ⟨867, 32, 6, 6, 44⟩,
  ⟨867, 33, 6, 8, 70⟩,
  ⟨867, 34, 6, 6, 70⟩,
  ⟨867, 64, 6, 6, 44⟩,
  ⟨867, 66, 6, 8, 70⟩,
  ⟨867, 256, 6, 6, 44⟩,
  ⟨867, 257, 6, 8, 70⟩,
  ⟨867, 258, 6, 8, 70⟩,
  ⟨867, 288, 6, 8, 70⟩,
  ⟨867, 289, 6, 8, 88⟩,
  ⟨867, 290, 6, 8, 86⟩,
  ⟨867, 320, 6, 8, 70⟩,
  ⟨867, 322, 6, 8, 88⟩,
  ⟨867, 512, 6, 6, 44⟩,
  ⟨867, 513, 6, 8, 70⟩,
  ⟨867, 514, 6, 8, 70⟩,
  ⟨867, 544, 6, 8, 70⟩,
  ⟨867, 545, 6, 8, 88⟩,
  ⟨867, 546, 6, 8, 86⟩,
  ⟨867, 576, 6, 8, 70⟩,
  ⟨867, 578, 6, 8, 88⟩,
  ⟨867, 768, 6, 8, 70⟩,
  ⟨867, 769, 4, 10, 88⟩,
  ⟨867, 770, 6, 8, 88⟩,
  ⟨867, 800, 6, 8, 88⟩,
  ⟨867, 801, 4, 10, 94⟩,
  ⟨867, 802, 6, 10, 94⟩,
  ⟨867, 832, 4, 10, 88⟩,
  ⟨867, 834, 4, 10, 94⟩,
  ⟨868, 4, 8, 6, 40⟩,
  ⟨868, 32, 8, 8, 40⟩,
  ⟨868, 36, 8, 8, 64⟩,
  ⟨868, 64, 8, 8, 40⟩,
  ⟨868, 68, 8, 8, 64⟩,
  ⟨868, 256, 8, 8, 40⟩,
  ⟨868, 260, 8, 8, 66⟩,
  ⟨868, 288, 8, 8, 68⟩,
  ⟨868, 292, 6, 10, 78⟩,
  ⟨868, 320, 8, 8, 68⟩,
  ⟨868, 324, 6, 10, 78⟩,
  ⟨868, 512, 8, 8, 40⟩,
  ⟨868, 516, 8, 8, 66⟩,
  ⟨868, 544, 8, 8, 68⟩,
  ⟨868, 548, 6, 10, 78⟩,
  ⟨868, 576, 8, 8, 68⟩,
  ⟨868, 580, 6, 10, 78⟩,
  ⟨868, 768, 6, 10, 66⟩,
  ⟨868, 772, 6, 10, 76⟩,
  ⟨868, 800, 6, 10, 76⟩,
  ⟨868, 804, 6, 10, 76⟩,
  ⟨868, 832, 6, 10, 76⟩,
  ⟨868, 836, 6, 10, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange867Keys : erdos1011PriceS10A6L7EdgeRange867Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange867Domain 867 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange867Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange867Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange867 {R J : Nat}
    (hR : 867 ≤ R ∧ R < 869) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange867Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange867Keys erdos1011PriceS10A6L7EdgeRange867Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange867
