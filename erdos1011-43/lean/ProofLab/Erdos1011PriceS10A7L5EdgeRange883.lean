import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange883Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange883Table : List Erdos1011PriceWitness := [
  ⟨883, 1, 6, 6, 42⟩,
  ⟨883, 2, 6, 4, 42⟩,
  ⟨883, 16, 6, 4, 42⟩,
  ⟨883, 18, 4, 6, 72⟩,
  ⟨883, 32, 6, 6, 42⟩,
  ⟨883, 33, 4, 6, 72⟩,
  ⟨883, 34, 4, 6, 72⟩,
  ⟨883, 48, 4, 6, 72⟩,
  ⟨883, 50, 4, 6, 88⟩,
  ⟨883, 64, 6, 6, 42⟩,
  ⟨883, 65, 4, 6, 72⟩,
  ⟨883, 66, 4, 6, 72⟩,
  ⟨883, 80, 4, 6, 72⟩,
  ⟨883, 82, 4, 6, 88⟩,
  ⟨883, 96, 4, 6, 72⟩,
  ⟨883, 97, 4, 8, 88⟩,
  ⟨883, 98, 4, 8, 88⟩,
  ⟨883, 112, 4, 8, 88⟩,
  ⟨883, 114, 4, 8, 98⟩,
  ⟨883, 256, 6, 6, 42⟩,
  ⟨883, 257, 4, 6, 72⟩,
  ⟨883, 258, 4, 6, 72⟩,
  ⟨883, 272, 4, 6, 72⟩,
  ⟨883, 274, 4, 6, 88⟩,
  ⟨883, 288, 4, 6, 72⟩,
  ⟨883, 289, 4, 8, 88⟩,
  ⟨883, 290, 4, 8, 88⟩,
  ⟨883, 304, 4, 8, 88⟩,
  ⟨883, 306, 4, 8, 98⟩,
  ⟨883, 320, 4, 6, 72⟩,
  ⟨883, 321, 4, 8, 88⟩,
  ⟨883, 322, 4, 8, 88⟩,
  ⟨883, 336, 4, 8, 88⟩,
  ⟨883, 338, 4, 8, 98⟩,
  ⟨883, 352, 4, 8, 88⟩,
  ⟨883, 353, 4, 10, 100⟩,
  ⟨883, 354, 4, 10, 100⟩,
  ⟨883, 368, 4, 10, 100⟩,
  ⟨883, 370, 4, 10, 104⟩,
  ⟨883, 512, 6, 6, 42⟩,
  ⟨883, 513, 4, 6, 72⟩,
  ⟨883, 514, 4, 6, 72⟩,
  ⟨883, 528, 4, 6, 72⟩,
  ⟨883, 530, 4, 6, 88⟩,
  ⟨883, 544, 4, 6, 72⟩,
  ⟨883, 545, 4, 8, 88⟩,
  ⟨883, 546, 4, 8, 88⟩,
  ⟨883, 560, 4, 8, 88⟩,
  ⟨883, 562, 4, 8, 98⟩,
  ⟨883, 576, 4, 6, 72⟩,
  ⟨883, 577, 4, 8, 88⟩,
  ⟨883, 578, 4, 8, 88⟩,
  ⟨883, 592, 4, 8, 88⟩,
  ⟨883, 594, 4, 8, 98⟩,
  ⟨883, 608, 4, 8, 88⟩,
  ⟨883, 609, 4, 10, 100⟩,
  ⟨883, 610, 4, 10, 100⟩,
  ⟨883, 624, 4, 10, 100⟩,
  ⟨883, 626, 4, 10, 104⟩,
  ⟨883, 768, 4, 6, 72⟩,
  ⟨883, 769, 4, 8, 88⟩,
  ⟨883, 770, 4, 8, 88⟩,
  ⟨883, 784, 4, 8, 88⟩,
  ⟨883, 786, 4, 8, 98⟩,
  ⟨883, 800, 4, 8, 88⟩,
  ⟨883, 801, 4, 10, 100⟩,
  ⟨883, 802, 4, 10, 100⟩,
  ⟨883, 816, 4, 10, 100⟩,
  ⟨883, 818, 4, 10, 104⟩,
  ⟨883, 832, 4, 8, 88⟩,
  ⟨883, 833, 4, 10, 100⟩,
  ⟨883, 834, 4, 10, 100⟩,
  ⟨883, 848, 4, 10, 100⟩,
  ⟨883, 850, 4, 10, 104⟩,
  ⟨883, 864, 4, 10, 100⟩,
  ⟨883, 865, 2, 12, 102⟩,
  ⟨883, 866, 2, 12, 104⟩,
  ⟨883, 880, 2, 12, 104⟩,
  ⟨883, 882, 2, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange883Keys : erdos1011PriceS10A7L5EdgeRange883Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange883Domain 883 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange883Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange883Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange883 {R J : Nat}
    (hR : 883 ≤ R ∧ R < 884) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange883Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange883Keys erdos1011PriceS10A7L5EdgeRange883Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange883
