/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
public import Li2Lean.P0.ConfigRectangleCache

@[expose] public section


namespace Li2Lean.P0.ConfigRectangleBounds
open Li2Lean.P0.CA.Pinned Li2Lean.P0.ConfigSegment
open Li2Lean.P0.ConfigQLogSegments Li2Lean.P0.ConfigQLogDecomposition
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def rowI (n : ℕ) (u v : List ℕ) (r : ℕ → ℕ → QI) (i : ℕ) : QI :=
  sumIdx n (fun j => QI.smul (densityQ u i * densityQ v j) (r i j))

def rowsI (m : ℕ) (tab : List QI) : QI := sumIdx m (fun i => tab.getD i (QI.pt 0))

theorem checkedRows_sound (m n : ℕ) (u v : List ℕ) (r : ℕ → ℕ → QI)
    (f : ℕ → ℕ → ℝ) (tab : List QI)
    (hc : ∀ i < m, QI.subset (rowI n u v r i) (tab.getD i (QI.pt 0)) = true)
    (hr : ∀ i < m, ∀ j < n, (r i j).Contains (f i j)) :
    (rowsI m tab).Contains (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
      referenceDensity u i * referenceDensity v j * f i j) := by
  apply sumIdx_sound
  intro i hi
  apply QI.mem_of_subset (hc i hi)
  apply sumIdx_sound
  intro j hj
  simpa only [Rat.cast_mul, densityQ_cast] using
    QI.mem_smul (densityQ u i * densityQ v j) (hr i hi j hj)

namespace FixedRows

theorem rowSum_decode (n : ℕ) (u v : List ℕ) (rect : ℕ → ℕ → QI) (i a : ℕ)
    (rawV : Digits) (rawRect : ℕ → Interval)
    (hi : densityQ u i = (a : ℚ) / (densityDen : ℚ))
    (hv : ∀ j < n, densityQ v j = (rawV.get j : ℚ) / (densityDen : ℚ))
    (hr : ∀ j < n, (rawRect j).decode meshDen = rect i j) :
    (rowSum a rawV rawRect n).decode rowDen = rowI n u v rect i := by
  unfold rowSum rowI
  apply decode_sum
  intro j hj
  have hd : (rowDen : ℚ) = ((densityDen : ℚ) * (densityDen : ℚ)) * (meshDen : ℚ) := by
    norm_num [rowDen, densityDen, meshDen]
  rw [hd, decode_scale _ _ _ _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    hr j hj, hi, hv j hj, div_mul_div_comm, natMulNotation, Nat.cast_mul]

theorem rowCheck_sound (n : ℕ) (u v : List ℕ) (rect : ℕ → ℕ → QI) (i a : ℕ)
    (rawV : Digits) (rawRect : ℕ → Interval)
    (hi : densityQ u i = (a : ℚ) / (densityDen : ℚ))
    (hv : ∀ j < n, densityQ v j = (rawV.get j : ℚ) / (densityDen : ℚ))
    (hr : ∀ j < n, (rawRect j).decode meshDen = rect i j)
    (tab : List QI) (raw : Table) (m : ℕ)
    (ht : tab = materialize m (fun k => (raw.get k).decode boundDen)) (hm : i < m)
    (h : subset (rowSum a rawV rawRect n) (raw.get i) rowDen boundDen = true) :
    QI.subset (rowI n u v rect i) (tab.getD i (QI.pt 0)) = true := by
  rw [ht, get_materialize _ _ _ _ hm, ← rowSum_decode n u v rect i a rawV rawRect hi hv hr]
  exact subset_sound _ _ _ _ (by decide +kernel) (by decide +kernel) h

theorem totalCheck_sound (tab : List QI) (raw : Table) (n : ℕ)
    (ht : tab = materialize n (fun i => (raw.get i).decode boundDen)) (target : Interval)
    (h : subset (sum raw.get n) target boundDen 100000 = true) :
    QI.subset (rowsI n tab) (target.decode 100000) = true := by
  have hs : (sum raw.get n).decode boundDen = rowsI n tab := by
    unfold rowsI
    apply decode_sum
    intro i hi
    rw [ht, get_materialize _ _ _ _ hi]
  rw [← hs]
  exact subset_sound _ _ _ _ (by decide +kernel) (by decide +kernel) h
def pinnedDensity : Digits := ⟨35, 12953744212044883149886951991201247146935030786248654035381145641783687166039996552129342579709909858302845456019699239338799618357429333358011790590254715999417246329293755839232721434577470274302210909799375837969268556839314438449496761972166983811270858736608704098062248577983309065558252084036097719500485001501831741682830404485121⟩

theorem pinnedDensity_eq : ConfigData.pinnedMassUnits = materialize 32 pinnedDensity.get := rfl

def frequencyDensity : Digits := ⟨35, 438685292833933333737522331968942005822552903109862417615907644056060007397404449438179625550114040401663742554374540379826136730780115061954032583314256135859363687109529773627641828420109583218482618348578853242457463780688894561096950971890481483242307595693808378813178178957592081894369659197719100748453271842966763376850839869271911542584325385442537043612463317684487858529742066372883132198907145389584872634228344397086465421701883119543791089818319085170192486151822637312556727041157542544973407603248705627567206165500721415368370858630731270779861469253522111675299100891440592647290856778536894708661449615252604643209477748468213542462028227864639391677835118610508711248169703577945835709646947275754864661753629241508880228276502286033314610834921803427676381613548064184626526281781489691905033501182790410426951932860927900817507937241756160087009699726446513225377262261105614169784932897378886306422861028837068006116372793217388531771376118816787266096227659061750212063525380135325046684425797732394057877195201116233114500847271318249141813568407132364426762438859500967936363645654483677518775567630225380470302702980842921244085010102273730074183374889914103252235397266858522701103203991146452845722349973309663859477444732137345477361559187398352896817445303559027931298709004392779582039281389656638728769731152914556⟩

theorem frequencyDensity_eq : ConfigData.frequencyMassUnits = materialize 160 frequencyDensity.get := rfl

end FixedRows

namespace FixedRows

def pinnedBoundsRaw : Table :=
  ⟨⟨1, 0⟩,
    ⟨36, 28127340478730575190551519434408111970361548917873652897600902637529215050917495289560096050229431225093213580186195493587741593329070380804868176467100318152326576820985631990415034605949815855191501636988052573057789013686582254842979173393900573588133563187657581487039747519314151849467580041489216893491509115711585344476744263555219212730369⟩,
    ⟨1, 0⟩,
    ⟨36, 28127315719416364356588992133606796359618562574402762781839222872431014861045676329183954827783860455773132053829126057793086135499439380348195195903724806269819587685296567369355240064934762913257549795502182075815233304006966014712726357453784470932983591076091246393140152409931891324988478975654540887183845454346905545554763527888167914962944⟩⟩

end FixedRows

def pinnedRows : List QI :=
  FixedRows.materialize 32 (fun i => (FixedRows.pinnedBoundsRaw.get i).decode FixedRows.boundDen)

namespace FixedRows

theorem pinnedRow_cert (i : ℕ) (hi : i < 32)
    (h : subset (rowSum (pinnedDensity.get i) pinnedDensity (fun j => diffRaw.get (diffIndex i j)) 32)
       (pinnedBoundsRaw.get i) rowDen boundDen = true) :
    QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect i)
      (pinnedRows.getD i (QI.pt 0)) = true :=
  rowCheck_sound 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect i _
    pinnedDensity (fun j => diffRaw.get (diffIndex i j))
    (density_decode _ _ _ _ pinnedDensity_eq hi)
    (fun j hj => density_decode _ _ _ _ pinnedDensity_eq hj)
    (fun j hj => diffRaw_decode i j (by omega) (by omega)) pinnedRows pinnedBoundsRaw 32 rfl hi h

end FixedRows

theorem pinnedRow0 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 0) (pinnedRows.getD 0 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 0 (by decide +kernel) (by decide +kernel)
theorem pinnedRow1 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 1) (pinnedRows.getD 1 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 1 (by decide +kernel) (by decide +kernel)
theorem pinnedRow2 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 2) (pinnedRows.getD 2 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 2 (by decide +kernel) (by decide +kernel)
theorem pinnedRow3 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 3) (pinnedRows.getD 3 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 3 (by decide +kernel) (by decide +kernel)
theorem pinnedRow4 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 4) (pinnedRows.getD 4 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 4 (by decide +kernel) (by decide +kernel)
theorem pinnedRow5 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 5) (pinnedRows.getD 5 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 5 (by decide +kernel) (by decide +kernel)
theorem pinnedRow6 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 6) (pinnedRows.getD 6 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 6 (by decide +kernel) (by decide +kernel)
theorem pinnedRow7 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 7) (pinnedRows.getD 7 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 7 (by decide +kernel) (by decide +kernel)
theorem pinnedRow8 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 8) (pinnedRows.getD 8 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 8 (by decide +kernel) (by decide +kernel)
theorem pinnedRow9 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 9) (pinnedRows.getD 9 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 9 (by decide +kernel) (by decide +kernel)
theorem pinnedRow10 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 10) (pinnedRows.getD 10 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 10 (by decide +kernel) (by decide +kernel)
theorem pinnedRow11 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 11) (pinnedRows.getD 11 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 11 (by decide +kernel) (by decide +kernel)
theorem pinnedRow12 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 12) (pinnedRows.getD 12 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 12 (by decide +kernel) (by decide +kernel)
theorem pinnedRow13 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 13) (pinnedRows.getD 13 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 13 (by decide +kernel) (by decide +kernel)
theorem pinnedRow14 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 14) (pinnedRows.getD 14 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 14 (by decide +kernel) (by decide +kernel)
theorem pinnedRow15 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 15) (pinnedRows.getD 15 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 15 (by decide +kernel) (by decide +kernel)
theorem pinnedRow16 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 16) (pinnedRows.getD 16 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 16 (by decide +kernel) (by decide +kernel)
theorem pinnedRow17 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 17) (pinnedRows.getD 17 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 17 (by decide +kernel) (by decide +kernel)
theorem pinnedRow18 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 18) (pinnedRows.getD 18 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 18 (by decide +kernel) (by decide +kernel)
theorem pinnedRow19 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 19) (pinnedRows.getD 19 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 19 (by decide +kernel) (by decide +kernel)
theorem pinnedRow20 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 20) (pinnedRows.getD 20 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 20 (by decide +kernel) (by decide +kernel)
theorem pinnedRow21 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 21) (pinnedRows.getD 21 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 21 (by decide +kernel) (by decide +kernel)
theorem pinnedRow22 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 22) (pinnedRows.getD 22 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 22 (by decide +kernel) (by decide +kernel)
theorem pinnedRow23 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 23) (pinnedRows.getD 23 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 23 (by decide +kernel) (by decide +kernel)
theorem pinnedRow24 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 24) (pinnedRows.getD 24 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 24 (by decide +kernel) (by decide +kernel)
theorem pinnedRow25 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 25) (pinnedRows.getD 25 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 25 (by decide +kernel) (by decide +kernel)
theorem pinnedRow26 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 26) (pinnedRows.getD 26 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 26 (by decide +kernel) (by decide +kernel)
theorem pinnedRow27 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 27) (pinnedRows.getD 27 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 27 (by decide +kernel) (by decide +kernel)
theorem pinnedRow28 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 28) (pinnedRows.getD 28 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 28 (by decide +kernel) (by decide +kernel)
theorem pinnedRow29 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 29) (pinnedRows.getD 29 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 29 (by decide +kernel) (by decide +kernel)
theorem pinnedRow30 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 30) (pinnedRows.getD 30 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 30 (by decide +kernel) (by decide +kernel)
theorem pinnedRow31 : QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect 31) (pinnedRows.getD 31 (QI.pt 0)) = true :=
  FixedRows.pinnedRow_cert 31 (by decide +kernel) (by decide +kernel)

theorem pinnedRows_check (i : ℕ) (hi : i < 32) :
    QI.subset (rowI 32 ConfigData.pinnedMassUnits ConfigData.pinnedMassUnits diffRect i) (pinnedRows.getD i (QI.pt 0)) = true := by
  interval_cases i
  · exact pinnedRow0
  · exact pinnedRow1
  · exact pinnedRow2
  · exact pinnedRow3
  · exact pinnedRow4
  · exact pinnedRow5
  · exact pinnedRow6
  · exact pinnedRow7
  · exact pinnedRow8
  · exact pinnedRow9
  · exact pinnedRow10
  · exact pinnedRow11
  · exact pinnedRow12
  · exact pinnedRow13
  · exact pinnedRow14
  · exact pinnedRow15
  · exact pinnedRow16
  · exact pinnedRow17
  · exact pinnedRow18
  · exact pinnedRow19
  · exact pinnedRow20
  · exact pinnedRow21
  · exact pinnedRow22
  · exact pinnedRow23
  · exact pinnedRow24
  · exact pinnedRow25
  · exact pinnedRow26
  · exact pinnedRow27
  · exact pinnedRow28
  · exact pinnedRow29
  · exact pinnedRow30
  · exact pinnedRow31

namespace FixedRows

def frequencyBoundsRaw : Table :=
  ⟨⟨31, 523838268954524411760460599416114702582479986444227428986002198737769415205732429724431430060887522603147476760918848340807572270547858427755347366634242901578262624586372848275038488568171864520494537818303678293831894321169963780109697390889993387486696935074984988955106331880295074558415306580120792519894015318647888835049260866718261742881776074106069074078668037466261070067633275733679202727877853603225019393297115788429760761013793601522135662023096028307917529409683375941956043491665404578664443231100123397552801759646804425078991860699663799055438554369283597153145942300631990412517388899693445359461398307006797923384557305068839425612075794801555995887395664925756313154273065518488422944619814926911039611704594517648386531167442093623027216158141780005165765846218202855059602452421343020044911204717425023961438251249864612243754371778550725180664589364608358689559358677240983623229008795175685141472619068326573897501156426100389669282409252619553670472375666451863253772687711825425643167327805500685160293661446969074112418300146245581212265972718162941127393632698254864951389089170819235674419501647281353158952375135069739004636601536862705118893167760701576169127936⟩,
    ⟨35, 724352926356432955981334123763273773153871138002454988411563426909415490576198932474931515311601578869616286906942583652502135698533700241421180675511030951322847931311453092975437973376725386183095473949768754679160262203556179579948541950318129964610024492052710846101125341266698054959764216159451924828446602374235645788852905321277778021054076523669764142339606520571219350304243039754259864841172234116650470418402832542554619332118686607522283231203818000890182308562243057717838981216075083668406828582485788351418722930684672568201461457748867835838583852289449118588978559675741722820132091609696400691140674852924344302683287130106874486041653976556699434682788782664497⟩,
    ⟨31, 523838912094408680399624552099319807557187473113314748705280049830324599514282722437116828486915885329103902123888643928577000180517301246115412618598996566537081794826284182491975589682039696397277577800378661382371475066717668973619584840350295710651053623301336091529050057686163692918050805473508975243443740071588094446625820167682552539135895233168321227023331100235495055934654549539891970438657428328681039251414365809563308532520063730097229785183803103267461434266276667932333114667001264477126632686089999425201425869332505546828637749271077419498874780405610622646968973251681758125523784001683902697924000749834127280737823099277230518699626346331966590810428523728817994953481451708569192575051785207369242483803765188540089190720411389047933913268535683156973813314813959193100624172726243686295168920128515006431198841163865251893310817071532806769817264284941746535909031246627762123108971939929781433082436617993505444421711538931667055545459201405170636768367128735401153536286060564728660619203465175530580030396339869759812441461648958226525613878723526222618223510513631757363168710267508638156951152186967333168867229893307258137574735812915238246280110342066311289372672⟩,
    ⟨35, 723175137831210871949946796186305129867177079526761074857481529471874573394901450586959805038509740246784160988670326454139769420695814321467028977960624466531144399803858455772256311953664546242133498066553909051038813555919124169920823372988378054595425876450702585699614734508712609009123028233465114735517287269847684900994937435791625578554704560711855865093850539623692059849132533844471178879548291666934501445594692872640499552327928980248884948370085524587630610441384464960891461690087776563853934136008762287986054362527517291378685645779620893464196582961217227229106463408492941999383603503063478846005301140028776365216504700927744004407505659308623071355873037735634⟩⟩

end FixedRows

def frequencyRows : List QI :=
  FixedRows.materialize 160 (fun i => (FixedRows.frequencyBoundsRaw.get i).decode FixedRows.boundDen)

namespace FixedRows

theorem frequencyRow_cert (i : ℕ) (hi : i < 160)
    (h : subset (rowSum (frequencyDensity.get i) frequencyDensity (fun j => diffRaw.get (diffIndex i j)) 160)
       (frequencyBoundsRaw.get i) rowDen boundDen = true) :
    QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect i)
      (frequencyRows.getD i (QI.pt 0)) = true :=
  rowCheck_sound 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect i _
    frequencyDensity (fun j => diffRaw.get (diffIndex i j))
    (density_decode _ _ _ _ frequencyDensity_eq hi)
    (fun j hj => density_decode _ _ _ _ frequencyDensity_eq hj)
    (fun j hj => diffRaw_decode i j hi hj) frequencyRows frequencyBoundsRaw 160 rfl hi h

end FixedRows

theorem frequencyRow0 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 0) (frequencyRows.getD 0 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 0 (by decide +kernel) (by decide +kernel)
theorem frequencyRow1 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 1) (frequencyRows.getD 1 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 1 (by decide +kernel) (by decide +kernel)
theorem frequencyRow2 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 2) (frequencyRows.getD 2 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 2 (by decide +kernel) (by decide +kernel)
theorem frequencyRow3 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 3) (frequencyRows.getD 3 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 3 (by decide +kernel) (by decide +kernel)
theorem frequencyRow4 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 4) (frequencyRows.getD 4 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 4 (by decide +kernel) (by decide +kernel)
theorem frequencyRow5 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 5) (frequencyRows.getD 5 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 5 (by decide +kernel) (by decide +kernel)
theorem frequencyRow6 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 6) (frequencyRows.getD 6 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 6 (by decide +kernel) (by decide +kernel)
theorem frequencyRow7 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 7) (frequencyRows.getD 7 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 7 (by decide +kernel) (by decide +kernel)
theorem frequencyRow8 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 8) (frequencyRows.getD 8 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 8 (by decide +kernel) (by decide +kernel)
theorem frequencyRow9 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 9) (frequencyRows.getD 9 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 9 (by decide +kernel) (by decide +kernel)
theorem frequencyRow10 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 10) (frequencyRows.getD 10 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 10 (by decide +kernel) (by decide +kernel)
theorem frequencyRow11 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 11) (frequencyRows.getD 11 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 11 (by decide +kernel) (by decide +kernel)
theorem frequencyRow12 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 12) (frequencyRows.getD 12 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 12 (by decide +kernel) (by decide +kernel)
theorem frequencyRow13 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 13) (frequencyRows.getD 13 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 13 (by decide +kernel) (by decide +kernel)
theorem frequencyRow14 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 14) (frequencyRows.getD 14 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 14 (by decide +kernel) (by decide +kernel)
theorem frequencyRow15 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 15) (frequencyRows.getD 15 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 15 (by decide +kernel) (by decide +kernel)
theorem frequencyRow16 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 16) (frequencyRows.getD 16 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 16 (by decide +kernel) (by decide +kernel)
theorem frequencyRow17 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 17) (frequencyRows.getD 17 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 17 (by decide +kernel) (by decide +kernel)
theorem frequencyRow18 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 18) (frequencyRows.getD 18 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 18 (by decide +kernel) (by decide +kernel)
theorem frequencyRow19 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 19) (frequencyRows.getD 19 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 19 (by decide +kernel) (by decide +kernel)
theorem frequencyRow20 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 20) (frequencyRows.getD 20 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 20 (by decide +kernel) (by decide +kernel)
theorem frequencyRow21 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 21) (frequencyRows.getD 21 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 21 (by decide +kernel) (by decide +kernel)
theorem frequencyRow22 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 22) (frequencyRows.getD 22 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 22 (by decide +kernel) (by decide +kernel)
theorem frequencyRow23 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 23) (frequencyRows.getD 23 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 23 (by decide +kernel) (by decide +kernel)
theorem frequencyRow24 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 24) (frequencyRows.getD 24 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 24 (by decide +kernel) (by decide +kernel)
theorem frequencyRow25 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 25) (frequencyRows.getD 25 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 25 (by decide +kernel) (by decide +kernel)
theorem frequencyRow26 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 26) (frequencyRows.getD 26 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 26 (by decide +kernel) (by decide +kernel)
theorem frequencyRow27 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 27) (frequencyRows.getD 27 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 27 (by decide +kernel) (by decide +kernel)
theorem frequencyRow28 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 28) (frequencyRows.getD 28 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 28 (by decide +kernel) (by decide +kernel)
theorem frequencyRow29 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 29) (frequencyRows.getD 29 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 29 (by decide +kernel) (by decide +kernel)
theorem frequencyRow30 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 30) (frequencyRows.getD 30 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 30 (by decide +kernel) (by decide +kernel)
theorem frequencyRow31 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 31) (frequencyRows.getD 31 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 31 (by decide +kernel) (by decide +kernel)
theorem frequencyRow32 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 32) (frequencyRows.getD 32 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 32 (by decide +kernel) (by decide +kernel)
theorem frequencyRow33 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 33) (frequencyRows.getD 33 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 33 (by decide +kernel) (by decide +kernel)
theorem frequencyRow34 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 34) (frequencyRows.getD 34 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 34 (by decide +kernel) (by decide +kernel)
theorem frequencyRow35 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 35) (frequencyRows.getD 35 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 35 (by decide +kernel) (by decide +kernel)
theorem frequencyRow36 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 36) (frequencyRows.getD 36 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 36 (by decide +kernel) (by decide +kernel)
theorem frequencyRow37 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 37) (frequencyRows.getD 37 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 37 (by decide +kernel) (by decide +kernel)
theorem frequencyRow38 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 38) (frequencyRows.getD 38 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 38 (by decide +kernel) (by decide +kernel)
theorem frequencyRow39 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 39) (frequencyRows.getD 39 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 39 (by decide +kernel) (by decide +kernel)
theorem frequencyRow40 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 40) (frequencyRows.getD 40 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 40 (by decide +kernel) (by decide +kernel)
theorem frequencyRow41 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 41) (frequencyRows.getD 41 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 41 (by decide +kernel) (by decide +kernel)
theorem frequencyRow42 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 42) (frequencyRows.getD 42 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 42 (by decide +kernel) (by decide +kernel)
theorem frequencyRow43 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 43) (frequencyRows.getD 43 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 43 (by decide +kernel) (by decide +kernel)
theorem frequencyRow44 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 44) (frequencyRows.getD 44 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 44 (by decide +kernel) (by decide +kernel)
theorem frequencyRow45 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 45) (frequencyRows.getD 45 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 45 (by decide +kernel) (by decide +kernel)
theorem frequencyRow46 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 46) (frequencyRows.getD 46 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 46 (by decide +kernel) (by decide +kernel)
theorem frequencyRow47 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 47) (frequencyRows.getD 47 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 47 (by decide +kernel) (by decide +kernel)
theorem frequencyRow48 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 48) (frequencyRows.getD 48 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 48 (by decide +kernel) (by decide +kernel)
theorem frequencyRow49 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 49) (frequencyRows.getD 49 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 49 (by decide +kernel) (by decide +kernel)
theorem frequencyRow50 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 50) (frequencyRows.getD 50 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 50 (by decide +kernel) (by decide +kernel)
theorem frequencyRow51 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 51) (frequencyRows.getD 51 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 51 (by decide +kernel) (by decide +kernel)
theorem frequencyRow52 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 52) (frequencyRows.getD 52 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 52 (by decide +kernel) (by decide +kernel)
theorem frequencyRow53 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 53) (frequencyRows.getD 53 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 53 (by decide +kernel) (by decide +kernel)
theorem frequencyRow54 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 54) (frequencyRows.getD 54 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 54 (by decide +kernel) (by decide +kernel)
theorem frequencyRow55 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 55) (frequencyRows.getD 55 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 55 (by decide +kernel) (by decide +kernel)
theorem frequencyRow56 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 56) (frequencyRows.getD 56 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 56 (by decide +kernel) (by decide +kernel)
theorem frequencyRow57 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 57) (frequencyRows.getD 57 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 57 (by decide +kernel) (by decide +kernel)
theorem frequencyRow58 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 58) (frequencyRows.getD 58 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 58 (by decide +kernel) (by decide +kernel)
theorem frequencyRow59 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 59) (frequencyRows.getD 59 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 59 (by decide +kernel) (by decide +kernel)
theorem frequencyRow60 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 60) (frequencyRows.getD 60 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 60 (by decide +kernel) (by decide +kernel)
theorem frequencyRow61 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 61) (frequencyRows.getD 61 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 61 (by decide +kernel) (by decide +kernel)
theorem frequencyRow62 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 62) (frequencyRows.getD 62 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 62 (by decide +kernel) (by decide +kernel)
theorem frequencyRow63 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 63) (frequencyRows.getD 63 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 63 (by decide +kernel) (by decide +kernel)
theorem frequencyRow64 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 64) (frequencyRows.getD 64 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 64 (by decide +kernel) (by decide +kernel)
theorem frequencyRow65 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 65) (frequencyRows.getD 65 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 65 (by decide +kernel) (by decide +kernel)
theorem frequencyRow66 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 66) (frequencyRows.getD 66 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 66 (by decide +kernel) (by decide +kernel)
theorem frequencyRow67 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 67) (frequencyRows.getD 67 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 67 (by decide +kernel) (by decide +kernel)
theorem frequencyRow68 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 68) (frequencyRows.getD 68 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 68 (by decide +kernel) (by decide +kernel)
theorem frequencyRow69 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 69) (frequencyRows.getD 69 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 69 (by decide +kernel) (by decide +kernel)
theorem frequencyRow70 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 70) (frequencyRows.getD 70 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 70 (by decide +kernel) (by decide +kernel)
theorem frequencyRow71 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 71) (frequencyRows.getD 71 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 71 (by decide +kernel) (by decide +kernel)
theorem frequencyRow72 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 72) (frequencyRows.getD 72 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 72 (by decide +kernel) (by decide +kernel)
theorem frequencyRow73 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 73) (frequencyRows.getD 73 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 73 (by decide +kernel) (by decide +kernel)
theorem frequencyRow74 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 74) (frequencyRows.getD 74 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 74 (by decide +kernel) (by decide +kernel)
theorem frequencyRow75 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 75) (frequencyRows.getD 75 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 75 (by decide +kernel) (by decide +kernel)
theorem frequencyRow76 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 76) (frequencyRows.getD 76 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 76 (by decide +kernel) (by decide +kernel)
theorem frequencyRow77 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 77) (frequencyRows.getD 77 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 77 (by decide +kernel) (by decide +kernel)
theorem frequencyRow78 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 78) (frequencyRows.getD 78 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 78 (by decide +kernel) (by decide +kernel)
theorem frequencyRow79 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 79) (frequencyRows.getD 79 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 79 (by decide +kernel) (by decide +kernel)
theorem frequencyRow80 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 80) (frequencyRows.getD 80 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 80 (by decide +kernel) (by decide +kernel)
theorem frequencyRow81 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 81) (frequencyRows.getD 81 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 81 (by decide +kernel) (by decide +kernel)
theorem frequencyRow82 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 82) (frequencyRows.getD 82 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 82 (by decide +kernel) (by decide +kernel)
theorem frequencyRow83 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 83) (frequencyRows.getD 83 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 83 (by decide +kernel) (by decide +kernel)
theorem frequencyRow84 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 84) (frequencyRows.getD 84 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 84 (by decide +kernel) (by decide +kernel)
theorem frequencyRow85 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 85) (frequencyRows.getD 85 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 85 (by decide +kernel) (by decide +kernel)
theorem frequencyRow86 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 86) (frequencyRows.getD 86 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 86 (by decide +kernel) (by decide +kernel)
theorem frequencyRow87 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 87) (frequencyRows.getD 87 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 87 (by decide +kernel) (by decide +kernel)
theorem frequencyRow88 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 88) (frequencyRows.getD 88 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 88 (by decide +kernel) (by decide +kernel)
theorem frequencyRow89 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 89) (frequencyRows.getD 89 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 89 (by decide +kernel) (by decide +kernel)
theorem frequencyRow90 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 90) (frequencyRows.getD 90 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 90 (by decide +kernel) (by decide +kernel)
theorem frequencyRow91 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 91) (frequencyRows.getD 91 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 91 (by decide +kernel) (by decide +kernel)
theorem frequencyRow92 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 92) (frequencyRows.getD 92 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 92 (by decide +kernel) (by decide +kernel)
theorem frequencyRow93 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 93) (frequencyRows.getD 93 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 93 (by decide +kernel) (by decide +kernel)
theorem frequencyRow94 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 94) (frequencyRows.getD 94 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 94 (by decide +kernel) (by decide +kernel)
theorem frequencyRow95 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 95) (frequencyRows.getD 95 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 95 (by decide +kernel) (by decide +kernel)
theorem frequencyRow96 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 96) (frequencyRows.getD 96 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 96 (by decide +kernel) (by decide +kernel)
theorem frequencyRow97 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 97) (frequencyRows.getD 97 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 97 (by decide +kernel) (by decide +kernel)
theorem frequencyRow98 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 98) (frequencyRows.getD 98 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 98 (by decide +kernel) (by decide +kernel)
theorem frequencyRow99 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 99) (frequencyRows.getD 99 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 99 (by decide +kernel) (by decide +kernel)
theorem frequencyRow100 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 100) (frequencyRows.getD 100 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 100 (by decide +kernel) (by decide +kernel)
theorem frequencyRow101 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 101) (frequencyRows.getD 101 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 101 (by decide +kernel) (by decide +kernel)
theorem frequencyRow102 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 102) (frequencyRows.getD 102 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 102 (by decide +kernel) (by decide +kernel)
theorem frequencyRow103 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 103) (frequencyRows.getD 103 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 103 (by decide +kernel) (by decide +kernel)
theorem frequencyRow104 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 104) (frequencyRows.getD 104 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 104 (by decide +kernel) (by decide +kernel)
theorem frequencyRow105 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 105) (frequencyRows.getD 105 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 105 (by decide +kernel) (by decide +kernel)
theorem frequencyRow106 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 106) (frequencyRows.getD 106 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 106 (by decide +kernel) (by decide +kernel)
theorem frequencyRow107 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 107) (frequencyRows.getD 107 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 107 (by decide +kernel) (by decide +kernel)
theorem frequencyRow108 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 108) (frequencyRows.getD 108 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 108 (by decide +kernel) (by decide +kernel)
theorem frequencyRow109 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 109) (frequencyRows.getD 109 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 109 (by decide +kernel) (by decide +kernel)
theorem frequencyRow110 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 110) (frequencyRows.getD 110 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 110 (by decide +kernel) (by decide +kernel)
theorem frequencyRow111 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 111) (frequencyRows.getD 111 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 111 (by decide +kernel) (by decide +kernel)
theorem frequencyRow112 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 112) (frequencyRows.getD 112 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 112 (by decide +kernel) (by decide +kernel)
theorem frequencyRow113 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 113) (frequencyRows.getD 113 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 113 (by decide +kernel) (by decide +kernel)
theorem frequencyRow114 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 114) (frequencyRows.getD 114 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 114 (by decide +kernel) (by decide +kernel)
theorem frequencyRow115 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 115) (frequencyRows.getD 115 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 115 (by decide +kernel) (by decide +kernel)
theorem frequencyRow116 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 116) (frequencyRows.getD 116 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 116 (by decide +kernel) (by decide +kernel)
theorem frequencyRow117 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 117) (frequencyRows.getD 117 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 117 (by decide +kernel) (by decide +kernel)
theorem frequencyRow118 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 118) (frequencyRows.getD 118 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 118 (by decide +kernel) (by decide +kernel)
theorem frequencyRow119 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 119) (frequencyRows.getD 119 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 119 (by decide +kernel) (by decide +kernel)
theorem frequencyRow120 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 120) (frequencyRows.getD 120 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 120 (by decide +kernel) (by decide +kernel)
theorem frequencyRow121 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 121) (frequencyRows.getD 121 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 121 (by decide +kernel) (by decide +kernel)
theorem frequencyRow122 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 122) (frequencyRows.getD 122 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 122 (by decide +kernel) (by decide +kernel)
theorem frequencyRow123 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 123) (frequencyRows.getD 123 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 123 (by decide +kernel) (by decide +kernel)
theorem frequencyRow124 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 124) (frequencyRows.getD 124 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 124 (by decide +kernel) (by decide +kernel)
theorem frequencyRow125 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 125) (frequencyRows.getD 125 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 125 (by decide +kernel) (by decide +kernel)
theorem frequencyRow126 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 126) (frequencyRows.getD 126 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 126 (by decide +kernel) (by decide +kernel)
theorem frequencyRow127 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 127) (frequencyRows.getD 127 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 127 (by decide +kernel) (by decide +kernel)
theorem frequencyRow128 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 128) (frequencyRows.getD 128 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 128 (by decide +kernel) (by decide +kernel)
theorem frequencyRow129 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 129) (frequencyRows.getD 129 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 129 (by decide +kernel) (by decide +kernel)
theorem frequencyRow130 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 130) (frequencyRows.getD 130 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 130 (by decide +kernel) (by decide +kernel)
theorem frequencyRow131 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 131) (frequencyRows.getD 131 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 131 (by decide +kernel) (by decide +kernel)
theorem frequencyRow132 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 132) (frequencyRows.getD 132 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 132 (by decide +kernel) (by decide +kernel)
theorem frequencyRow133 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 133) (frequencyRows.getD 133 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 133 (by decide +kernel) (by decide +kernel)
theorem frequencyRow134 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 134) (frequencyRows.getD 134 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 134 (by decide +kernel) (by decide +kernel)
theorem frequencyRow135 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 135) (frequencyRows.getD 135 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 135 (by decide +kernel) (by decide +kernel)
theorem frequencyRow136 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 136) (frequencyRows.getD 136 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 136 (by decide +kernel) (by decide +kernel)
theorem frequencyRow137 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 137) (frequencyRows.getD 137 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 137 (by decide +kernel) (by decide +kernel)
theorem frequencyRow138 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 138) (frequencyRows.getD 138 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 138 (by decide +kernel) (by decide +kernel)
theorem frequencyRow139 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 139) (frequencyRows.getD 139 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 139 (by decide +kernel) (by decide +kernel)
theorem frequencyRow140 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 140) (frequencyRows.getD 140 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 140 (by decide +kernel) (by decide +kernel)
theorem frequencyRow141 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 141) (frequencyRows.getD 141 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 141 (by decide +kernel) (by decide +kernel)
theorem frequencyRow142 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 142) (frequencyRows.getD 142 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 142 (by decide +kernel) (by decide +kernel)
theorem frequencyRow143 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 143) (frequencyRows.getD 143 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 143 (by decide +kernel) (by decide +kernel)
theorem frequencyRow144 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 144) (frequencyRows.getD 144 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 144 (by decide +kernel) (by decide +kernel)
theorem frequencyRow145 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 145) (frequencyRows.getD 145 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 145 (by decide +kernel) (by decide +kernel)
theorem frequencyRow146 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 146) (frequencyRows.getD 146 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 146 (by decide +kernel) (by decide +kernel)
theorem frequencyRow147 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 147) (frequencyRows.getD 147 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 147 (by decide +kernel) (by decide +kernel)
theorem frequencyRow148 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 148) (frequencyRows.getD 148 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 148 (by decide +kernel) (by decide +kernel)
theorem frequencyRow149 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 149) (frequencyRows.getD 149 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 149 (by decide +kernel) (by decide +kernel)
theorem frequencyRow150 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 150) (frequencyRows.getD 150 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 150 (by decide +kernel) (by decide +kernel)
theorem frequencyRow151 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 151) (frequencyRows.getD 151 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 151 (by decide +kernel) (by decide +kernel)
theorem frequencyRow152 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 152) (frequencyRows.getD 152 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 152 (by decide +kernel) (by decide +kernel)
theorem frequencyRow153 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 153) (frequencyRows.getD 153 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 153 (by decide +kernel) (by decide +kernel)
theorem frequencyRow154 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 154) (frequencyRows.getD 154 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 154 (by decide +kernel) (by decide +kernel)
theorem frequencyRow155 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 155) (frequencyRows.getD 155 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 155 (by decide +kernel) (by decide +kernel)
theorem frequencyRow156 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 156) (frequencyRows.getD 156 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 156 (by decide +kernel) (by decide +kernel)
theorem frequencyRow157 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 157) (frequencyRows.getD 157 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 157 (by decide +kernel) (by decide +kernel)
theorem frequencyRow158 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 158) (frequencyRows.getD 158 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 158 (by decide +kernel) (by decide +kernel)
theorem frequencyRow159 : QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect 159) (frequencyRows.getD 159 (QI.pt 0)) = true :=
  FixedRows.frequencyRow_cert 159 (by decide +kernel) (by decide +kernel)

theorem frequencyRows_check (i : ℕ) (hi : i < 160) :
    QI.subset (rowI 160 ConfigData.frequencyMassUnits ConfigData.frequencyMassUnits diffRect i) (frequencyRows.getD i (QI.pt 0)) = true := by
  interval_cases i
  · exact frequencyRow0
  · exact frequencyRow1
  · exact frequencyRow2
  · exact frequencyRow3
  · exact frequencyRow4
  · exact frequencyRow5
  · exact frequencyRow6
  · exact frequencyRow7
  · exact frequencyRow8
  · exact frequencyRow9
  · exact frequencyRow10
  · exact frequencyRow11
  · exact frequencyRow12
  · exact frequencyRow13
  · exact frequencyRow14
  · exact frequencyRow15
  · exact frequencyRow16
  · exact frequencyRow17
  · exact frequencyRow18
  · exact frequencyRow19
  · exact frequencyRow20
  · exact frequencyRow21
  · exact frequencyRow22
  · exact frequencyRow23
  · exact frequencyRow24
  · exact frequencyRow25
  · exact frequencyRow26
  · exact frequencyRow27
  · exact frequencyRow28
  · exact frequencyRow29
  · exact frequencyRow30
  · exact frequencyRow31
  · exact frequencyRow32
  · exact frequencyRow33
  · exact frequencyRow34
  · exact frequencyRow35
  · exact frequencyRow36
  · exact frequencyRow37
  · exact frequencyRow38
  · exact frequencyRow39
  · exact frequencyRow40
  · exact frequencyRow41
  · exact frequencyRow42
  · exact frequencyRow43
  · exact frequencyRow44
  · exact frequencyRow45
  · exact frequencyRow46
  · exact frequencyRow47
  · exact frequencyRow48
  · exact frequencyRow49
  · exact frequencyRow50
  · exact frequencyRow51
  · exact frequencyRow52
  · exact frequencyRow53
  · exact frequencyRow54
  · exact frequencyRow55
  · exact frequencyRow56
  · exact frequencyRow57
  · exact frequencyRow58
  · exact frequencyRow59
  · exact frequencyRow60
  · exact frequencyRow61
  · exact frequencyRow62
  · exact frequencyRow63
  · exact frequencyRow64
  · exact frequencyRow65
  · exact frequencyRow66
  · exact frequencyRow67
  · exact frequencyRow68
  · exact frequencyRow69
  · exact frequencyRow70
  · exact frequencyRow71
  · exact frequencyRow72
  · exact frequencyRow73
  · exact frequencyRow74
  · exact frequencyRow75
  · exact frequencyRow76
  · exact frequencyRow77
  · exact frequencyRow78
  · exact frequencyRow79
  · exact frequencyRow80
  · exact frequencyRow81
  · exact frequencyRow82
  · exact frequencyRow83
  · exact frequencyRow84
  · exact frequencyRow85
  · exact frequencyRow86
  · exact frequencyRow87
  · exact frequencyRow88
  · exact frequencyRow89
  · exact frequencyRow90
  · exact frequencyRow91
  · exact frequencyRow92
  · exact frequencyRow93
  · exact frequencyRow94
  · exact frequencyRow95
  · exact frequencyRow96
  · exact frequencyRow97
  · exact frequencyRow98
  · exact frequencyRow99
  · exact frequencyRow100
  · exact frequencyRow101
  · exact frequencyRow102
  · exact frequencyRow103
  · exact frequencyRow104
  · exact frequencyRow105
  · exact frequencyRow106
  · exact frequencyRow107
  · exact frequencyRow108
  · exact frequencyRow109
  · exact frequencyRow110
  · exact frequencyRow111
  · exact frequencyRow112
  · exact frequencyRow113
  · exact frequencyRow114
  · exact frequencyRow115
  · exact frequencyRow116
  · exact frequencyRow117
  · exact frequencyRow118
  · exact frequencyRow119
  · exact frequencyRow120
  · exact frequencyRow121
  · exact frequencyRow122
  · exact frequencyRow123
  · exact frequencyRow124
  · exact frequencyRow125
  · exact frequencyRow126
  · exact frequencyRow127
  · exact frequencyRow128
  · exact frequencyRow129
  · exact frequencyRow130
  · exact frequencyRow131
  · exact frequencyRow132
  · exact frequencyRow133
  · exact frequencyRow134
  · exact frequencyRow135
  · exact frequencyRow136
  · exact frequencyRow137
  · exact frequencyRow138
  · exact frequencyRow139
  · exact frequencyRow140
  · exact frequencyRow141
  · exact frequencyRow142
  · exact frequencyRow143
  · exact frequencyRow144
  · exact frequencyRow145
  · exact frequencyRow146
  · exact frequencyRow147
  · exact frequencyRow148
  · exact frequencyRow149
  · exact frequencyRow150
  · exact frequencyRow151
  · exact frequencyRow152
  · exact frequencyRow153
  · exact frequencyRow154
  · exact frequencyRow155
  · exact frequencyRow156
  · exact frequencyRow157
  · exact frequencyRow158
  · exact frequencyRow159

namespace FixedRows

def crossBoundsRaw : Table :=
  ⟨⟨35, 12366767265937631604369185534506895879513320245656391549993023997156959891210444760179474890643898219470833607186106015273670701970952413812295122369279484060487497769361071747638110307121643248383334099216742968015118422802035794546129719347098791371199545532391506381778346798281430663014078127910750012228009712773197510799300988239872⟩,
    ⟨1, 0⟩,
    ⟨35, 12366783183913039179907036376389885131324254308124142677499059602640921175542312379440518036848199129558784605188293426872726377146765039208897691365437164402448051051107815936464156027883558791513285774101078042341223810973160979136696788702947625545437327321439874277106966381613863140386025480449891595924082493516979227869471720865793⟩,
    ⟨1, 0⟩⟩

end FixedRows

def crossRows : List QI :=
  FixedRows.materialize 32 (fun i => (FixedRows.crossBoundsRaw.get i).decode FixedRows.boundDen)

namespace FixedRows

theorem crossRow_cert (i : ℕ) (hi : i < 32)
    (h : subset (rowSum (pinnedDensity.get i) frequencyDensity (fun j => plusRaw.get (i + j)) 160)
       (crossBoundsRaw.get i) rowDen boundDen = true) :
    QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect i)
      (crossRows.getD i (QI.pt 0)) = true :=
  rowCheck_sound 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect i _
    frequencyDensity (fun j => plusRaw.get (i + j))
    (density_decode _ _ _ _ pinnedDensity_eq hi)
    (fun j hj => density_decode _ _ _ _ frequencyDensity_eq hj)
    (fun j hj => plusRaw_decode i j hi hj) crossRows crossBoundsRaw 32 rfl hi h

end FixedRows

theorem crossRow0 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 0) (crossRows.getD 0 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 0 (by decide +kernel) (by decide +kernel)
theorem crossRow1 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 1) (crossRows.getD 1 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 1 (by decide +kernel) (by decide +kernel)
theorem crossRow2 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 2) (crossRows.getD 2 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 2 (by decide +kernel) (by decide +kernel)
theorem crossRow3 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 3) (crossRows.getD 3 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 3 (by decide +kernel) (by decide +kernel)
theorem crossRow4 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 4) (crossRows.getD 4 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 4 (by decide +kernel) (by decide +kernel)
theorem crossRow5 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 5) (crossRows.getD 5 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 5 (by decide +kernel) (by decide +kernel)
theorem crossRow6 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 6) (crossRows.getD 6 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 6 (by decide +kernel) (by decide +kernel)
theorem crossRow7 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 7) (crossRows.getD 7 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 7 (by decide +kernel) (by decide +kernel)
theorem crossRow8 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 8) (crossRows.getD 8 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 8 (by decide +kernel) (by decide +kernel)
theorem crossRow9 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 9) (crossRows.getD 9 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 9 (by decide +kernel) (by decide +kernel)
theorem crossRow10 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 10) (crossRows.getD 10 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 10 (by decide +kernel) (by decide +kernel)
theorem crossRow11 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 11) (crossRows.getD 11 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 11 (by decide +kernel) (by decide +kernel)
theorem crossRow12 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 12) (crossRows.getD 12 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 12 (by decide +kernel) (by decide +kernel)
theorem crossRow13 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 13) (crossRows.getD 13 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 13 (by decide +kernel) (by decide +kernel)
theorem crossRow14 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 14) (crossRows.getD 14 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 14 (by decide +kernel) (by decide +kernel)
theorem crossRow15 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 15) (crossRows.getD 15 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 15 (by decide +kernel) (by decide +kernel)
theorem crossRow16 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 16) (crossRows.getD 16 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 16 (by decide +kernel) (by decide +kernel)
theorem crossRow17 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 17) (crossRows.getD 17 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 17 (by decide +kernel) (by decide +kernel)
theorem crossRow18 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 18) (crossRows.getD 18 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 18 (by decide +kernel) (by decide +kernel)
theorem crossRow19 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 19) (crossRows.getD 19 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 19 (by decide +kernel) (by decide +kernel)
theorem crossRow20 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 20) (crossRows.getD 20 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 20 (by decide +kernel) (by decide +kernel)
theorem crossRow21 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 21) (crossRows.getD 21 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 21 (by decide +kernel) (by decide +kernel)
theorem crossRow22 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 22) (crossRows.getD 22 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 22 (by decide +kernel) (by decide +kernel)
theorem crossRow23 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 23) (crossRows.getD 23 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 23 (by decide +kernel) (by decide +kernel)
theorem crossRow24 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 24) (crossRows.getD 24 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 24 (by decide +kernel) (by decide +kernel)
theorem crossRow25 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 25) (crossRows.getD 25 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 25 (by decide +kernel) (by decide +kernel)
theorem crossRow26 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 26) (crossRows.getD 26 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 26 (by decide +kernel) (by decide +kernel)
theorem crossRow27 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 27) (crossRows.getD 27 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 27 (by decide +kernel) (by decide +kernel)
theorem crossRow28 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 28) (crossRows.getD 28 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 28 (by decide +kernel) (by decide +kernel)
theorem crossRow29 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 29) (crossRows.getD 29 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 29 (by decide +kernel) (by decide +kernel)
theorem crossRow30 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 30) (crossRows.getD 30 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 30 (by decide +kernel) (by decide +kernel)
theorem crossRow31 : QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect 31) (crossRows.getD 31 (QI.pt 0)) = true :=
  FixedRows.crossRow_cert 31 (by decide +kernel) (by decide +kernel)

theorem crossRows_check (i : ℕ) (hi : i < 32) :
    QI.subset (rowI 160 ConfigData.pinnedMassUnits ConfigData.frequencyMassUnits plusRect i) (crossRows.getD i (QI.pt 0)) = true := by
  interval_cases i
  · exact crossRow0
  · exact crossRow1
  · exact crossRow2
  · exact crossRow3
  · exact crossRow4
  · exact crossRow5
  · exact crossRow6
  · exact crossRow7
  · exact crossRow8
  · exact crossRow9
  · exact crossRow10
  · exact crossRow11
  · exact crossRow12
  · exact crossRow13
  · exact crossRow14
  · exact crossRow15
  · exact crossRow16
  · exact crossRow17
  · exact crossRow18
  · exact crossRow19
  · exact crossRow20
  · exact crossRow21
  · exact crossRow22
  · exact crossRow23
  · exact crossRow24
  · exact crossRow25
  · exact crossRow26
  · exact crossRow27
  · exact crossRow28
  · exact crossRow29
  · exact crossRow30
  · exact crossRow31


theorem pinnedRows_sound : (rowsI 32 pinnedRows).Contains pinnedSelfEnergy := by
  rw [pinnedSelfEnergy, pinnedSelfEnergy_eq_rectangleSum]
  exact checkedRows_sound _ _ _ _ _ _ _ pinnedRows_check (fun i _ j _ => diffRect_sound (1/4) i j)

theorem frequencyRows_sound : (rowsI 160 frequencyRows).Contains frequencySelfEnergy := by
  rw [frequencySelfEnergy, frequencySelfEnergy_eq_rectangleSum]
  exact checkedRows_sound _ _ _ _ _ _ _ frequencyRows_check (fun i _ j _ => diffRect_sound (1/2) i j)

theorem crossRows_sound : (rowsI 32 crossRows).Contains pinnedFrequencyCross := by
  rw [pinnedFrequencyCross, pinnedReflectedFrequencyEnergy_eq_rectangleSum]
  exact checkedRows_sound _ _ _ _ _ _ _ crossRows_check (fun i _ j _ => plusRect_sound i j)

end Li2Lean.P0.ConfigRectangleBounds

end
