import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range867Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range867Table : List Erdos1011PriceWitness := [
  ⟨867, 1, 6, 6, 44⟩,
  ⟨867, 2, 6, 6, 44⟩,
  ⟨867, 32, 6, 6, 44⟩,
  ⟨867, 33, 6, 8, 70⟩,
  ⟨867, 34, 6, 8, 70⟩,
  ⟨867, 64, 6, 6, 44⟩,
  ⟨867, 65, 6, 8, 70⟩,
  ⟨867, 66, 6, 8, 70⟩,
  ⟨867, 96, 6, 8, 70⟩,
  ⟨867, 97, 6, 8, 88⟩,
  ⟨867, 98, 6, 8, 88⟩,
  ⟨867, 256, 6, 6, 44⟩,
  ⟨867, 257, 6, 8, 70⟩,
  ⟨867, 258, 6, 8, 70⟩,
  ⟨867, 288, 6, 8, 70⟩,
  ⟨867, 289, 6, 8, 88⟩,
  ⟨867, 290, 6, 8, 88⟩,
  ⟨867, 320, 6, 8, 70⟩,
  ⟨867, 321, 6, 8, 88⟩,
  ⟨867, 322, 6, 8, 88⟩,
  ⟨867, 352, 4, 10, 86⟩,
  ⟨867, 353, 4, 10, 88⟩,
  ⟨867, 354, 4, 10, 88⟩,
  ⟨867, 512, 6, 6, 44⟩,
  ⟨867, 513, 6, 8, 70⟩,
  ⟨867, 514, 6, 8, 70⟩,
  ⟨867, 544, 6, 8, 70⟩,
  ⟨867, 545, 6, 8, 88⟩,
  ⟨867, 546, 6, 8, 88⟩,
  ⟨867, 576, 6, 8, 70⟩,
  ⟨867, 577, 6, 8, 88⟩,
  ⟨867, 578, 6, 8, 88⟩,
  ⟨867, 608, 4, 10, 86⟩,
  ⟨867, 609, 4, 10, 88⟩,
  ⟨867, 610, 4, 10, 88⟩,
  ⟨867, 768, 6, 8, 70⟩,
  ⟨867, 769, 6, 8, 88⟩,
  ⟨867, 770, 6, 8, 88⟩,
  ⟨867, 800, 4, 10, 86⟩,
  ⟨867, 801, 4, 10, 88⟩,
  ⟨867, 802, 4, 10, 88⟩,
  ⟨867, 832, 4, 10, 86⟩,
  ⟨867, 833, 4, 10, 88⟩,
  ⟨867, 834, 4, 10, 88⟩,
  ⟨867, 864, 4, 10, 80⟩,
  ⟨867, 865, 2, 10, 74⟩,
  ⟨867, 866, 2, 10, 74⟩,
  ⟨868, 4, 8, 6, 38⟩,
  ⟨868, 32, 8, 8, 40⟩,
  ⟨868, 36, 8, 8, 64⟩,
  ⟨868, 64, 8, 8, 40⟩,
  ⟨868, 68, 8, 8, 64⟩,
  ⟨868, 96, 6, 10, 68⟩,
  ⟨868, 100, 6, 10, 78⟩,
  ⟨868, 256, 8, 8, 40⟩,
  ⟨868, 260, 8, 8, 64⟩,
  ⟨868, 288, 6, 10, 68⟩,
  ⟨868, 292, 6, 10, 78⟩,
  ⟨868, 320, 6, 10, 68⟩,
  ⟨868, 324, 6, 10, 78⟩,
  ⟨868, 352, 6, 10, 72⟩,
  ⟨868, 356, 6, 10, 70⟩,
  ⟨868, 512, 8, 8, 40⟩,
  ⟨868, 516, 8, 8, 64⟩,
  ⟨868, 544, 6, 10, 68⟩,
  ⟨868, 548, 6, 10, 78⟩,
  ⟨868, 576, 6, 10, 68⟩,
  ⟨868, 580, 6, 10, 78⟩,
  ⟨868, 608, 6, 10, 72⟩,
  ⟨868, 612, 6, 10, 70⟩,
  ⟨868, 768, 6, 10, 68⟩,
  ⟨868, 772, 6, 10, 78⟩,
  ⟨868, 800, 6, 10, 72⟩,
  ⟨868, 804, 6, 10, 70⟩,
  ⟨868, 832, 6, 10, 72⟩,
  ⟨868, 836, 6, 10, 70⟩,
  ⟨868, 864, 4, 10, 60⟩,
  ⟨868, 868, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L5Range867Keys : erdos1011PriceS10A5L5Range867Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range867Domain 867 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range867Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range867Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range867 {R J : Nat}
    (hR : 867 ≤ R ∧ R < 869) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range867Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range867Keys erdos1011PriceS10A5L5Range867Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range867
